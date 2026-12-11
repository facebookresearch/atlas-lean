# Testing membership in a subsemiring one degree at a time

Let $A=\bigoplus_{i\in I} A_i$ be a unital semiring internally graded by an additive monoid $I$ with decidable equality. The pieces are additive submonoids, $1\in A_0$, and $A_i A_j\subseteq A_{i+j}$; neither the product in $A$ nor addition in $I$ is required to commute. Let $B$ be a subsemiring that is closed under all degree projections. For $a\in A$ write $a_i$ for its degree-$i$ component, viewed as an element of $A$. Then

$$a\in B\quad\Longleftrightarrow\quad a_i\in B\ \text{for every }i\in I.$$

## Sources

- R. Hazrat, [*Graded Rings and Graded Grothendieck Groups*](https://arxiv.org/pdf/1405.5071v4), arXiv:1405.5071v4 (2 February 2016), §1.1.5, p. 25, directly after (1.6), for the analogous meaning of a graded subring in the book’s abelian-group grading convention (Introduction, pp. 8–9). This is not a reference for the general semiring case.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [DirectSum.SetLike.IsHomogeneous.mem_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Subsemiring.lean#L32 "DirectSum.SetLike.IsHomogeneous.mem_iff").
