# Fourier degree characterizes sums of finite-alphabet juntas

Take independent inputs on a finite nonempty alphabet, each with the same positive
probabilities summing to one. Choose a real orthonormal basis of one-symbol functions
for the weighted inner product (orthonormality with the constant basis vector already
normalizes the weights), indexed by a finite set with one distinguished index for the constant one.
A real table on $n$ symbols is a finite sum of terms each depending on at most $k$ positions
if and only if every product Fourier coefficient with more than $k$ nonconstant factors
vanishes. A coefficient is the product-law mean of the table times that basis product.
This degree-bound formulation includes the zero table and $n=0$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Definition 8.32 and Proposition 8.33, p. 215, identify junta-sum degree with maximum Fourier support size for nonzero functions; Corollary 8.20, p. 213, gives vanishing outside the variables of a junta. The degree-bound equivalence including the zero table and empty input is proved here.
