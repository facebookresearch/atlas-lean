# A dimension bound for real and conjugate evaluations

Let $H_j$ be the space of real forms of degree $j$ in $n$ variables, where $n,d\ge1$ are integers. Take a finite set in $\mathbb C^n$ consisting of $k$ real points $r_i$ and $m$ distinct pairs $z_j,\overline{z_j}$ of nonreal points. For nonzero $\lambda_i\in\mathbb R$ and nonzero $\mu_j\in\mathbb C$, put

$$
\ell(h)=\sum_{i=1}^k\lambda_i h(r_i)+\sum_{j=1}^m\left(\mu_j h(z_j)+\overline{\mu_j}h(\overline{z_j})\right)\qquad(h\in H_{2d}).
$$

Let $E:H_d\to\mathbb R^{k+2m}$ record all $q(r_i)$ and the real and imaginary parts of each $q(z_j)$. If $\ell(q^2)\ge0$ for all $q\in H_d$, then

$$
\dim_{\mathbb R} E(H_d)\le k+m.
$$

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Homogeneity for a choice of variable weights](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weighted-homogeneity.md) with weight one on every variable.
- [Homogeneous weights add under multiplication](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weight-of-a-product.md) with weight one on every variable.
- [Linear map](../../../modules/linear-map.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)

## Proof depends on

- [Diagonalization of quadratic forms](../../../../LinearAlgebra/bilinear-and-quadratic-forms/diagonalization-of-quadratic-forms.md)
- The signs of the eigenvalues of the two-variable real quadratic form for each conjugate pair, and the dimension formula for a sum of two subspaces.

## Sources

- Grigoriy Blekherman, [*Nonnegative polynomials and sums of squares*](https://arxiv.org/pdf/1010.3465v2), arXiv:1010.3465v2 (8 February 2012), §4.1, Lemma 4.2 and proof, p. 12, and Corollary 4.3, p. 13. The [arXiv listing](https://arxiv.org/abs/1010.3465v2) states that the paper was accepted to the *Journal of the AMS* (arXiv:1010.3465v2, listing read 19 December 2026).
- Mathlib: [Submodule.finrank_sup_add_finrank_inf_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean#L53 "Submodule.finrank_sup_add_finrank_inf_eq") for the subspace dimension formula.
