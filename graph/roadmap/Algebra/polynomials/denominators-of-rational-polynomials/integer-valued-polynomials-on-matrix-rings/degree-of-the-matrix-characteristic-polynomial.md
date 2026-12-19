# Degree of the characteristic polynomial of a matrix

Let $R$ be a nonzero commutative ring with identity and let $I$ be a finite index set with decidable equality. If $A$ is a square matrix over $R$ indexed by $I$, then

$$
\deg_{\mathbb N}\det(X\operatorname{Id}_I-A)=\#I.
$$

The entries of $A$ are included as constants. Here $\deg_{\mathbb N}$ takes the value zero on the zero polynomial. The formula includes $I=\varnothing$.

## Sources

- Mathlib, [`Matrix.charpoly_natDegree_eq_dim`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/Coeff.lean#L114-L116 "Matrix.charpoly_natDegree_eq_dim"). For the conventions in the statement: [`Matrix.charmatrix`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean#L49-L50 "Matrix.charmatrix"), [`Matrix.charpoly`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean#L140-L141 "Matrix.charpoly"), [`Polynomial.natDegree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L51-L52 "Polynomial.natDegree").
