# Word reversal fixes the image of the coefficient semiring

Let $R$ be a commutative semiring with identity and $F=R\langle X\rangle$ the free associative unital algebra on a set $X$. Let $c:R\to F$ be its coefficient map and let $*$ denote word reversal on $F$. For each $r\in R$,

$$c(r)^*=c(r).$$

Thus the star used here leaves the coefficient itself unchanged; the formula does not apply a separate involution to $r$.

## Sources

- I. Klep and M. Schweighofer, [*Sums of hermitian squares and the BMV conjecture*](https://arxiv.org/pdf/0710.1074v1), arXiv:0710.1074v1 (4 October 2007), p. 2, paragraph immediately before Definition 1.3, for the fact that the real scalars are fixed in the two-letter algebra. Here the pinned theorem concerns the image of an arbitrary commutative semiring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [FreeAlgebra.star_algebraMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/Free.lean#L70 "FreeAlgebra.star_algebraMap").
