# Monicity of the characteristic polynomial of a matrix

Let $R$ be a commutative ring with identity and $I$ a finite index set with decidable equality. For every square matrix $A$ over $R$ indexed by $I$, the characteristic polynomial

$$
\det(X\operatorname{Id}_I-A)\in R[X]
$$

is monic. Here the entries of $A$ are regarded as constant polynomials. The empty index set and the zero ring are allowed. Monic means that the leading coefficient is $1_R$, using the coefficient at index zero for the zero polynomial.

## Sources

- Mathlib, [`Matrix.charpoly_monic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/Coeff.lean#L118 "Matrix.charpoly_monic"). For the conventions in the statement: [`Matrix.charmatrix`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean#L49-L50 "Matrix.charmatrix"), [`Matrix.charpoly`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean#L140-L141 "Matrix.charpoly"), [`Polynomial.natDegree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L51-L52 "Polynomial.natDegree"), [`Polynomial.leadingCoeff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L55-L56 "Polynomial.leadingCoeff"), [`Polynomial.Monic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L59-L60 "Polynomial.Monic").
