import Mathlib

open scoped BigOperators

/-- Equation (1.8), with both summation bounds inclusive. -/
def ChenSunTarget.doubleSum (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), ∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
    legendreSym p ((j : ℤ) ^ 2 + (j : ℤ) * k)

/-- The generator of the quadratic field for p congruent to 3 modulo 4
satisfies X² - X + (p+1)/4 = 0. These carrier definitions follow
TrureTuring's QuadraticOrderMaximal.lean. -/
def ChenSunTarget.orderA (p : ℕ) : ℤ := (-(p : ℤ) - 1) / 4

abbrev ChenSunTarget.Field (p : ℕ) :=
  QuadraticAlgebra ℚ (ChenSunTarget.orderA p : ℚ) ((1 : ℤ) : ℚ)

theorem ChenSunTarget.order_discr (p : ℕ) [Fact (p % 4 = 3)] :
    QuadraticAlgebra.discr (ChenSunTarget.orderA p) 1 = -(p : ℤ) := by
  have hp4 : (p : ℤ) % 4 = 3 := by exact_mod_cast (Fact.out : p % 4 = 3)
  simp only [QuadraticAlgebra.discr_def, one_pow, ChenSunTarget.orderA]
  omega

instance ChenSunTarget.nonsquare_discr (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    Fact (¬ IsSquare (QuadraticAlgebra.discr (ChenSunTarget.orderA p : ℚ) (1 : ℚ))) := by
  constructor
  rw [show (1 : ℚ) = ((1 : ℤ) : ℚ) by norm_num,
    QuadraticAlgebra.discr_intCast, ChenSunTarget.order_discr]
  intro h
  have hp : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have := h.nonneg
  push_cast at this
  linarith

instance ChenSunTarget.nonsquare_discr_intCast (p : ℕ) [Fact p.Prime]
    [Fact (p % 4 = 3)] :
    Fact (¬ IsSquare (QuadraticAlgebra.discr (ChenSunTarget.orderA p : ℚ) ((1 : ℤ) : ℚ))) := by
  simpa only [Int.cast_one] using ChenSunTarget.nonsquare_discr p

instance ChenSunTarget.prime_numberField (p : ℕ) [Fact p.Prime]
    [Fact (p % 4 = 3)] : NumberField (ChenSunTarget.Field p) :=
  NumberField.of_module_finite ℚ _

/-- The class number of the ring of integers of Q(sqrt(-p)). -/
noncomputable abbrev ChenSunTarget.imaginaryClassNumber (p : ℕ) [Fact p.Prime]
    [Fact (p % 4 = 3)] : ℕ := NumberField.classNumber (ChenSunTarget.Field p)

/-- The four values in (1.11). Every prime greater than 3 lies in one of these branches. -/
noncomputable def ChenSunTarget.originalResidue (p : ℕ) [Fact p.Prime] : ℤ :=
  if p % 8 = 1 then 4 * (1 - (-1 : ℤ) ^ ((p - 1) / 8)) else
  if p % 8 = 5 then -2 else
  if h4 : p % 4 = 3 then
    letI : Fact (p % 4 = 3) := ⟨h4⟩
    let h := ChenSunTarget.imaginaryClassNumber p
    (if p % 8 = 3 then (p : ℤ) + 1 else 2) - (-1 : ℤ) ^ ((h - 1) / 2) * h
  else 0

/-- Chen and Sun, Conjecture 1.1 of arXiv:2409.08213v4. -/
def wishpool_target_prop : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    Int.ModEq 16 (ChenSunTarget.doubleSum p) (ChenSunTarget.originalResidue p)
