# Nonlocal divergence and gradient operators

Given an antisymmetric two-point vector kernel $\boldsymbol{\alpha}(x, y) = -\boldsymbol{\alpha}(y, x)$ with interaction horizon $\delta > 0$, the nonlocal divergence $\mathcal{D}$ maps two-point fields to point fields and its formal $L^2$ adjoint $\mathcal{D}^*$ defines the nonlocal gradient of scalar fields.

Let $d \ge 1$, $k \ge 1$, and $\delta > 0$. Let $\boldsymbol{\alpha}$ be a measurable $\mathbb{R}^k$-valued two-point mapping on $\mathbb{R}^d \times \mathbb{R}^d$ that is antisymmetric,

$$
\boldsymbol{\alpha}(y, x) = -\boldsymbol{\alpha}(x, y) \qquad \text{for a.e. } x, y \in \mathbb{R}^d,
$$

and vanishes for $|x - y| > \delta$.

**(1) Nonlocal divergence.** For a two-point vector field $\boldsymbol{\nu}$ on $\mathbb{R}^d \times \mathbb{R}^d$ with values in $\mathbb{R}^k$ such that the integrand below is integrable in $y$ over $\mathbb{R}^d$, the nonlocal divergence $\mathcal{D}(\boldsymbol{\nu}) : \mathbb{R}^d \to \mathbb{R}$ is

$$
\mathcal{D}(\boldsymbol{\nu})(x) = \int_{\mathbb{R}^d} \bigl(\boldsymbol{\nu}(x, y) + \boldsymbol{\nu}(y, x)\bigr) \cdot \boldsymbol{\alpha}(x, y) \,dy.
$$

**(2) Nonlocal gradient (formal adjoint).** For a scalar point field $u : \mathbb{R}^d \to \mathbb{R}$, the nonlocal gradient $\mathcal{D}^*(u) : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^k$ is the symmetric two-point vector field

$$
\mathcal{D}^*(u)(x, y) = -\bigl(u(y) - u(x)\bigr)\,\boldsymbol{\alpha}(x, y).
$$

**(3) Two-point adjoint identity.** Whenever $(|u(x)| + |u(y)|)|\boldsymbol{\nu} \cdot \boldsymbol{\alpha}|$ is integrable on $\mathbb{R}^d \times \mathbb{R}^d$, swapping $(x, y)$ and using antisymmetry of $\boldsymbol{\alpha}$ yields

$$
\int_{\mathbb{R}^d} u(x)\,\mathcal{D}(\boldsymbol{\nu})(x)\,dx = \int_{\mathbb{R}^d} \int_{\mathbb{R}^d} \mathcal{D}^*(u)(x, y) \cdot \boldsymbol{\nu}(x, y)\,dy\,dx.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- [Q. Du, M. Gunzburger, R. B. Lehoucq and K. Zhou, *A Nonlocal Vector Calculus, Nonlocal Volume-Constrained Problems, and Nonlocal Balance Laws*, Math. Models Methods Appl. Sci. 23(3) (2013), 493–540](https://doi.org/10.1142/s0218202512500546), Section 2.1, equations (2.1)–(2.5).
- [M. Gunzburger and R. B. Lehoucq, *A Nonlocal Vector Calculus with Application to Nonlocal Boundary Value Problems*, Multiscale Model. Simul. 8(5) (2010), 1581–1598](https://doi.org/10.1137/090766607), Section 2.
- [Q. Du, *Nonlocal Modeling, Analysis, and Computation*, CBMS-NSF Regional Conference Series in Applied Mathematics 94, SIAM, 2019](https://doi.org/10.1137/1.9781611975628), Chapter 1, Section 1.2.
