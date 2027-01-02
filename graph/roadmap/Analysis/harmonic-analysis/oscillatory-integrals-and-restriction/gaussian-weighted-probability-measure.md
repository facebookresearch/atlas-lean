# Gaussian-weighted probability measure for a perturbed mixture

**Definition (Bennett–Carbery–Tao, Section 4, proof of Proposition 4.1).** Let $f_j$ be a [perturbed Gaussian mixture](perturbed-gaussian-mixtures.md) with a positive measure $\mu_j$ of nonzero total mass on the space $\Omega_j$ of matrix–velocity pairs. For fixed $t\geq 0$ and $x\in\mathbb R^d$, the Gaussian-weighted probability measure $\nu_{j,t,x}$ on $\Omega_j$ is given by

$$
d\nu_{j,t,x}(A,v)
=
\frac{\exp\!\left(-\pi\langle A(x-tv),x-tv\rangle\right)}{f_j(t,x)}\,d\mu_j(A,v),
$$

where $\langle\cdot,\cdot\rangle$ is the Euclidean inner product. The denominator is the integral of the numerator against $\mu_j$. It is positive because the Gaussian weight is strictly positive and $\mu_j$ has nonzero mass.

## Depends on

- [Perturbed Gaussian mixtures](perturbed-gaussian-mixtures.md)

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 4, proof of Proposition 4.1, p. 279, the displayed probability measure preceding equation (29). [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
