# Continuum zero-boundary Gaussian free field

The continuum zero-boundary Gaussian free field on a planar Greenian domain $D$ is defined as the centered Gaussian process indexed by the Dirichlet Hilbert space $H_0^1(D)$ with covariance $(f, g)_\nabla$.

Let $D \subsetneq \mathbb{C}$ be a bounded (or Greenian) planar domain with Dirichlet Hilbert space $(H_0^1(D), (\cdot, \cdot)_\nabla)$ and Green's function $G_D(x, y)$. The **continuum zero-boundary Gaussian free field (GFF)** on $D$ is the centered Gaussian Hilbert process $\{(h, f)_\nabla : f \in H_0^1(D)\}$ with covariance $\operatorname{Cov}((h, f)_\nabla, (h, g)_\nabla) = (f, g)_\nabla$. Equivalently, for test functions $\rho_1, \rho_2 \in C_c^\infty(D)$, pairing against $h$ via $(h, \rho) := (h, (-\frac{1}{2\pi}\Delta)^{-1}\rho)_\nabla$ defines a centered Gaussian family with covariance

$$
\operatorname{Cov}\bigl((h, \rho_1), (h, \rho_2)\bigr) = \iint_{D \times D} \rho_1(x)\, G_D(x, y)\, \rho_2(y)\, dx\, dy.
$$


## Depends on

- [Planar Dirichlet inner product and Green's function](continuum-dirichlet-inner-product-and-green-function.md)

## Proof depends on

- [Planar Dirichlet inner product and Green's function](continuum-dirichlet-inner-product-and-green-function.md)

## Sources

- S. Sheffield, *Gaussian free fields for mathematicians*, Probab. Theory Related Fields 139 (2007), 521–541, [Springer](https://doi.org/10.1007/s00440-006-0050-1), Sections 2.3 and 2.4.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492); numbering as in arXiv:2404.16642v2, Chapter 1, Section 1.3, Theorem 1.29 and Definition 1.30.
