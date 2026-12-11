# A subsemiring closed under all degree projections

Let $A=\bigoplus_{i\in I} A_i$ be a unital semiring internally graded by an additive monoid $I$ with decidable equality. The pieces are additive submonoids, $1\in A_0$, and $A_i A_j\subseteq A_{i+j}$; neither the product in $A$ nor addition in $I$ is required to commute. A **homogeneous subsemiring** is a subsemiring $B\subseteq A$ with the following property: for every $b\in B$ and every $i\in I$, the degree-$i$ component of $b$, viewed in $A$, belongs to $B$. As a subsemiring it contains $0$ and $1$ and is closed under addition and internal products; it is not required to absorb multiplication by arbitrary elements of $A$.

## Sources

- R. Hazrat, [*Graded Rings and Graded Grothendieck Groups*](https://arxiv.org/pdf/1405.5071v4), arXiv:1405.5071v4 (2 February 2016), §1.1.5, p. 25, directly after (1.6), for the analogous meaning of a graded subring in the book’s abelian-group grading convention (Introduction, pp. 8–9). This is not a reference for the general semiring case.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousSubsemiring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Subsemiring.lean#L37 "HomogeneousSubsemiring").
