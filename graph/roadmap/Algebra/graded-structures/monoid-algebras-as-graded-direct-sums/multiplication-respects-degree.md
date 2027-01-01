# Multiplication adds degrees in monoid order

Let $R$ be a commutative semiring with identity, let $M,D$ be monoids written additively, and let $f:M\to D$ preserve addition and zero. In the monoid algebra $R[M]$, write $A_i$ for the submodule of finite sums supported on exponents $m$ with $f(m)=i$. The unit belongs to $A_0$, and whenever $x\in A_i$ and $y\in A_j$, their product belongs to $A_{i+j}$. Multiplication in $R[M]$ sends $(a[m])(b[n])$ to $(ab)[m+n]$. Neither exponent addition nor degree addition is assumed commutative, so the asserted component for $xy$ is $A_{i+j}$ in that order. No equality $A_iA_j=A_{i+j}$ is asserted.

## Sources

- R. Hazrat, [*Graded Rings and Graded Grothendieck Groups*](https://arxiv.org/pdf/1405.5071v4), arXiv:1405.5071v4 (2 February 2016), §1.1.1, definition and Proposition 1.1.1(1), pp. 11–12; §1.1.2, opening construction, p. 15, for multiplication and the degree of the identity in the book’s abelian grading-group setting (§1.1.1, p. 11). These passages do not state the full monoid and semiring generality.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AddMonoidAlgebra.gradeBy.gradedMonoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Grading.lean#L89 "AddMonoidAlgebra.gradeBy.gradedMonoid").
