-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Arith.CharacterSums.ChenSunOriginal

open D5.S3.Arith.CharacterSums.ChenSunDoubleCharacter

theorem wishpool_solution : wishpool_target_prop := by
  intro p hPrime hp
  change Int.ModEq 16 (doubleSum p) (originalResidue p)
  exact full_original p hp
