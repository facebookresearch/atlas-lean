# Generalized Matrix Decomposition biplot

Generalized matrix decomposition of a column-centered real matrix of rank `K`.
For positive definite sample and variable kernels, the leading `q ≤ K` singular triplets
of `H^{1/2} X R^{1/2}` give a global constrained minimizer after multiplication by
`H^{-1/2}` and `R^{-1/2}`. Distinct positive singular values make every minimizer equivalent
under component permutations and common signs. Identity kernels give truncated SVD.
For positive semidefinite `H` and `R = I`, every GMD solution with nonincreasing values
has a two-component GMD solution given by its first two columns when `2 ≤ q`.
These columns define the sample, variable, and new-sample biplot, with explained variability
measured by the decrease in weighted squared loss. Total-energy and variable-share identities
hold for every exact reconstruction with `Uᵀ H U = I` and `Vᵀ V = I`.
Statistical fractions require positive total energy. Semidefinite kernels alone carry
no assertion of feasibility or existence. Double-centered squared Euclidean row distances
recover the sample Gram matrix.

## Sources

- Y. Wang, T. W. Randolph, A. Shojaie, J. Ma, "The generalized matrix decomposition biplot and its application to microbiome data", mSystems 4:e00504-19 (2019), Materials and Methods, Equation 3 and Proposition 1, and Discussion, https://doi.org/10.1128/mSystems.00504-19; G. I. Allen, L. Grosenick, J. Taylor, "A generalized least-square matrix decomposition", Journal of the American Statistical Association 109(505) (2014), 145–159, Section 2.2, problem (4), and Section 2.3, Theorem 1 and Corollary 4, https://doi.org/10.1080/01621459.2013.852978.
