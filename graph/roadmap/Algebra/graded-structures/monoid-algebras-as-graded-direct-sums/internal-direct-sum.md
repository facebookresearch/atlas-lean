# The fiber components form an internal direct sum

Let $R$ be a commutative semiring with identity, let $M,D$ be monoids written additively, and let $f:M\to D$ preserve addition and zero. Assume equality in $D$ is decidable. In the monoid algebra $R[M]$, write $A_i$ for the submodule of finite sums supported on exponents $m$ with $f(m)=i$. The summation map

$$\bigoplus_{i\in D} A_i\longrightarrow R[M],\qquad (x_i)_i\longmapsto\sum_i x_i$$

is bijective. In other words, each element has exactly one finitely supported family of homogeneous components with that sum. Finiteness concerns the family of nonzero components, not $M$, $D$, or the fibers of $f$.

## Sources

- R. Hazrat, [*Graded Rings and Graded Grothendieck Groups*](https://arxiv.org/pdf/1405.5071v4), arXiv:1405.5071v4 (2 February 2016), Example 1.1.2, p. 12, for the direct-sum decomposition of an integral group ring, and §1.1.2, p. 15, for the direct-sum description after applying a homomorphism of abelian grading groups. The declaration treats monoid exponents and degrees.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AddMonoidAlgebra.gradeBy.isInternal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Grading.lean#L187 "AddMonoidAlgebra.gradeBy.isInternal").
