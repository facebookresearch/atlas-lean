# The natural component is the image of a coefficient insertion

Let $R$ be a commutative semiring with identity. For a set $M$, write $R[M]$ additively for the finitely supported coefficient functions $M\to R$, written as finite sums $\sum_m a_m[m]$. Use each exponent as its own degree label. For $m\in M$ let $\ell_m:R\to R[M]$ send $a$ to the single term $a[m]$, and let $A_m$ denote the natural degree-$m$ submodule. Then

$$A_m=\operatorname{im}(\ell_m).$$

Thus this particular component consists of the scalar multiples of the formal basis vector at $m$, including zero. The assertion only involves the additive and scalar structure of $R[M]$.

## Sources

- R. Hazrat, [*Graded Rings and Graded Grothendieck Groups*](https://arxiv.org/pdf/1405.5071v4), arXiv:1405.5071v4 (2 February 2016), Example 1.1.2, p. 12, for the natural component of the integral group ring. The pinned equality is an equality of submodules for commutative semiring coefficients and an arbitrary exponent set.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AddMonoidAlgebra.grade_eq_lsingle_range](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Grading.lean#L73 "AddMonoidAlgebra.grade_eq_lsingle_range").
