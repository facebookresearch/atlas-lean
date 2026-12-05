# Continuum zero-boundary Gaussian free field

The continuum zero-boundary Gaussian free field on a planar Greenian domain $D$ is defined as the centered Gaussian process indexed by the Dirichlet Hilbert space $H_0^1(D)$ with covariance $(f, g)_\nabla$.

Let $D \subsetneq \mathbb{C}$ be a bounded (or Greenian) planar domain with Dirichlet Hilbert space $(H_0^1(D), (\cdot, \cdot)_\nabla)$ and Green's function $G_D(x, y)$. The **continuum zero-boundary Gaussian free field (GFF)** on $D$ is the centered Gaussian Hilbert process $\{(h, f)_\nabla : f \in H_0^1(D)\}$ with covariance $\operatorname{Cov}((h, f)_\nabla, (h, g)_\nabla) = (f, g)_\nabla$. Equivalently, for test functions $\rho_1, \rho_2 \in C_c^\infty(D)$, pairing against $h$ via $(h, \rho) := (h, (-\frac{1}{2\pi}\Delta)^{-1}\rho)_\nabla$ defines a centered Gaussian family with covariance

$$
\operatorname{Cov}\bigl((h, \rho_1), (h, \rho_2)\bigr) = \iint_{D \times D} \rho_1(x)\, G_D(x, y)\, \rho_2(y)\, dx\, dy.
$$

If $(e_n)_{n \ge 1}$ is any orthonormal basis of $H_0^1(D)$ and $(\alpha_n)_{n \ge 1}$ are i.i.d. $\mathcal{N}(0, 1)$ variables, the series $h = \sum_{n=1}^\infty \alpha_n e_n$ does not converge pointwise, but on bounded $D$ it converges almost surely in the negative Sobolev space $H^{-\varepsilon}(D)$ for every $\varepsilon > 0$.

## Depends on

- [Conformal invariance of the planar Dirichlet inner product and Green's function](continuum-dirichlet-inner-product-and-green-function.md)

## Proof depends on

- [Conformal invariance of the planar Dirichlet inner product and Green's function](continuum-dirichlet-inner-product-and-green-function.md)

## Sources

- S. Sheffield, *Gaussian free fields for mathematicians*, Probab. Theory Related Fields 139 (2007), 521–541, [Springer](https://doi.org/10.1007/s00440-006-0050-1), Section 2.1 and Proposition 2.7 (pp. 524–528).
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492), Chapter 1 (continuum zero-boundary GFF).
