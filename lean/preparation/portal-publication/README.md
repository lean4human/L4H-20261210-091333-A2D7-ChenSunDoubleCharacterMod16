# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chen–Sun Conjecture 1.1 on the double Legendre-symbol sum modulo sixteen

## Original statement

    For every prime $p>3$, define the double character sum by
    
    $$
    d_p=\sum_{j=1}^{n}\sum_{k=1}^{n}\left(\frac{j^2+jk}{p}\right).
    $$
    
    Prove the following congruence in all four residue classes of $p$ modulo $8$.
    
    $$
    d_p\equiv
    \begin{cases}
    4\bigl(1-(-1)^{(p-1)/8}\bigr), & p\equiv1\pmod8,\\
    -2, & p\equiv5\pmod8,\\
    p+1-(-1)^{(h(-p)-1)/2}h(-p), & p\equiv3\pmod8,\\
    2-(-1)^{(h(-p)-1)/2}h(-p), & p\equiv7\pmod8
    \end{cases}
    \pmod{16}.
    $$

## Source or original work

    Deyi Chen and Zhi-Wei Sun, On determinants involving (j+k/p) ± (j−k/p), arXiv:2409.08213v4 (1 April 2025), DOI 10.48550/arXiv.2409.08213. §1, p. 4, Conjecture 1.1, equation (1.11). The sum is defined on p. 3 in (1.8), and h(−p) is defined on p. 2 after (1.5).

## Definitions and assumptions

    Let $p>3$ be a prime and $n=(p-1)/2$. The notation $\left(\frac{a}{p}\right)$ denotes the integer-valued Legendre symbol. For $p\equiv3\pmod4$, let $h(-p)$ be the ideal class number of the imaginary quadratic field $\mathbb{Q}(\sqrt{-p})$, using its ring of integers.
