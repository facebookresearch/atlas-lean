# The homogeneous core of a subsemiring

Let $A=\bigoplus_{i\in I} A_i$ be a unital semiring internally graded by an additive monoid $I$ with decidable equality. The pieces are additive submonoids, $1\in A_0$, and $A_i A_j\subseteq A_{i+j}$; neither the product in $A$ nor addition in $I$ is required to commute. Let $B\subseteq A$ be any subsemiring. Its **homogeneous core** is the homogeneous subsemiring with underlying subsemiring

$$\left\langle\bigcup_{i\in I}(B\cap A_i)\right\rangle_{\mathrm{subsemiring}},$$

where the brackets mean the smallest unital subsemiring containing the indicated set. The construction takes homogeneous elements already in $B$; it does not first project arbitrary elements of $B$ into $A$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Subsemiring.homogeneousCore](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Subsemiring.lean#L114 "Subsemiring.homogeneousCore").
