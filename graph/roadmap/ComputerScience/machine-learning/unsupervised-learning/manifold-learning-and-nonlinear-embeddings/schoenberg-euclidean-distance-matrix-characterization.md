# Schoenberg-Young-Householder characterization behind classical MDS

A matrix of squared dissimilarities comes from points in $\mathbb R^r$ exactly when its double-centered version is positive semidefinite of rank at most $r$, and classical multidimensional scaling then recovers the configuration.

**Theorem (Schoenberg; Young–Householder).** Let $n\ge1$, let $D=(d_{ij}^2)\in\mathbb R^{n\times n}$ be symmetric with zero diagonal and nonnegative entries, let $J=I-\frac1n\mathbf 1\mathbf 1^\top$, and let $B=-\frac12JDJ$. Then there are points $x_1,\dots,x_n\in\mathbb R^r$ with $\|x_i-x_j\|^2=d_{ij}^2$ for all $i,j$ if and only if $B$ is positive semidefinite with $\operatorname{rank}B\le r$. In that case, let $s=\operatorname{rank}B$ and write $B=\sum_{l=1}^s\mu_lu_lu_l^\top$ with $\mu_1\ge\cdots\ge\mu_s>0$ and orthonormal $u_1,\dots,u_s\in\mathbb R^n$; the configuration

$$
x_i=\big(\sqrt{\mu_1}\,u_{1,i},\dots,\sqrt{\mu_s}\,u_{s,i},0,\dots,0\big)\in\mathbb R^r,\qquad i=1,\dots,n,
$$

padded with $r-s$ zeros, realizes $D$, is centered ($\sum_ix_i=0$), and is unique up to orthogonal transformations of $\mathbb R^r$ among centered realizations. For a general symmetric $D$, truncating the spectral decomposition of $B$ to its top $r$ positive eigenvalues gives the classical multidimensional scaling configuration, whose Gram matrix is the best positive semidefinite approximation of $B$ of rank at most $r$ in Frobenius norm.

## Depends on

- [Double center sq Euclidean Dist of centered](../../../../LinearAlgebra/special-matrices/double-centering-of-squared-euclidean-distances/double-center-sq-euclidean-dist-of-cente.md)
- [Gram matrix of a family of vectors](../../../../LinearAlgebra/positive-definite-matrices/gram-matrices/recording-pairwise-inner-products.md)
- [Eigenvalues of a symmetric matrix in decreasing order](../../../../Probability/linear-models-multivariate/principal-component-analysis/ordered-eigenvalues.md)
- [Ordered orthonormal eigenbasis of a symmetric matrix](../../../../Probability/linear-models-multivariate/principal-component-analysis/ordered-eigenbasis.md)

## Proof depends on

- [Double center sq Euclidean Dist of centered](../../../../LinearAlgebra/special-matrices/double-centering-of-squared-euclidean-distances/double-center-sq-euclidean-dist-of-cente.md)
- [Ordered eigenvalues are decreasing](../../../../Probability/linear-models-multivariate/principal-component-analysis/ordered-eigenvalues-antitone.md)
- [Ordered eigenbasis vectors are eigenvectors](../../../../Probability/linear-models-multivariate/principal-component-analysis/mul-vec-ordered-eigenbasis.md)
- [Spectral decomposition along an orthonormal eigenbasis](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/eq-sum-smul-vec-mul-vec-of-mul-vec-eq.md)
- [Eigenvalues of a positive semidefinite matrix are nonnegative](../../../../Probability/linear-models-multivariate/principal-component-analysis/ordered-eigenvalues-nonneg.md)
- [Dimension of the orthogonal complement](../../../../Analysis/hilbert-spaces/orthogonal-complement-dimension.md)
- [Existence of an orthonormal basis in finite dimensions](../../../../Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)
- [Real bases with equal Gram matrices differ by a linear isometry](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/exists-linear-isometry-equiv-of-inner-eq.md)
- [Eckart–Young, best-approximation form](../../../../Probability/linear-models-multivariate/principal-component-analysis/is-least-frobenius-sub-sq.md)

## Sources

- I. J. Schoenberg, *Remarks to Maurice Fréchet's article 'Sur la définition axiomatique d'une classe d'espace distancés vectoriellement applicable sur l'espace de Hilbert'*, Annals of Mathematics 36(3) (1935), Theorem 1. <https://doi.org/10.2307/1968654>
- G. Young and A. S. Householder, *Discussion of a set of points in terms of their mutual distances*, Psychometrika 3(1) (1938), main theorem. <https://doi.org/10.1007/BF02287916>
