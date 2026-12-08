# Nonlocal curl and weighted operators

In three dimensions, an antisymmetric two-point vector kernel $\boldsymbol{\alpha}$ defines a nonlocal curl $\mathcal{C}$ and adjoint $\mathcal{C}^*$ satisfying $\mathcal{D}(\mathcal{C}^* \mathbf{v}) = 0$ and $\mathcal{C}(\mathcal{D}^* u) = \mathbf{0}$, while symmetric weights $\omega(x, y)$ induce point-to-point nonlocal gradient and divergence operators.

Let $\boldsymbol{\alpha}$ be a measurable $\mathbb{R}^d$-valued kernel on $\mathbb{R}^d \times \mathbb{R}^d$ that is antisymmetric ($\boldsymbol{\alpha}(y, x) = -\boldsymbol{\alpha}(x, y)$ a.e.), and supported in $|x - y| \le \delta$ for $\delta > 0$.

**(1) Nonlocal curl and its adjoint for $d = 3$.** For a two-point field $\boldsymbol{\nu} : \mathbb{R}^3 \times \mathbb{R}^3 \to \mathbb{R}^3$ and a point field $\mathbf{v} : \mathbb{R}^3 \to \mathbb{R}^3$, define (under integrability of the integrand)

$$
\mathcal{C}(\boldsymbol{\nu})(x) = \int_{\mathbb{R}^3} \boldsymbol{\alpha}(x, y) \times \bigl(\boldsymbol{\nu}(x, y) + \boldsymbol{\nu}(y, x)\bigr)\,dy, \qquad \mathcal{C}^*(\mathbf{v})(x, y) = \boldsymbol{\alpha}(x, y) \times \bigl(\mathbf{v}(y) - \mathbf{v}(x)\bigr).
$$

Under joint integrability,

$$
\int_{\mathbb{R}^3} \mathbf{v}(x) \cdot \mathcal{C}(\boldsymbol{\nu})(x)\,dx = \int_{\mathbb{R}^3} \int_{\mathbb{R}^3} \mathcal{C}^*(\mathbf{v})(x, y) \cdot \boldsymbol{\nu}(x, y)\,dy\,dx.
$$

Because $\boldsymbol{\alpha} \times \boldsymbol{\alpha} = \mathbf{0}$ and $\boldsymbol{\alpha} \cdot (\boldsymbol{\alpha} \times \mathbf{w}) = 0$, the exact nonlocal complex identities

$$
\mathcal{C}\bigl(\mathcal{D}^* u\bigr) = \mathbf{0}, \qquad \mathcal{D}\bigl(\mathcal{C}^* \mathbf{v}\bigr) = 0
$$

hold whenever the defining integrals converge.

**(2) Weighted point-to-point operators in any dimension $d \ge 1$.** Given a symmetric nonnegative scalar weight $\omega : \mathbb{R}^d \times \mathbb{R}^d \to [0, \infty)$ ($\omega(y, x) = \omega(x, y)$ a.e.) supported in $|x - y| \le \delta$, the weighted nonlocal divergence of $\mathbf{v} : \mathbb{R}^d \to \mathbb{R}^d$ and the weighted nonlocal gradient of $u : \mathbb{R}^d \to \mathbb{R}$ are

$$
\mathcal{D}_\omega(\mathbf{v})(x) = \int_{\mathbb{R}^d} \bigl(\mathbf{v}(x) + \mathbf{v}(y)\bigr) \cdot \boldsymbol{\alpha}(x, y)\,\omega(x, y)\,dy, \qquad \mathcal{G}_\omega(u)(x) = -\int_{\mathbb{R}^d} \bigl(u(y) - u(x)\bigr)\,\boldsymbol{\alpha}(x, y)\,\omega(x, y)\,dy,
$$

which satisfy the point-to-point adjoint identity

$$
\int_{\mathbb{R}^d} u(x)\,\mathcal{D}_\omega(\mathbf{v})(x)\,dx = \int_{\mathbb{R}^d} \mathcal{G}_\omega(u)(x) \cdot \mathbf{v}(x)\,dx
$$

under joint integrability.

## Depends on

- [Nonlocal divergence and gradient operators](nonlocal-divergence-and-gradient-operators.md)

## Proof depends on

- [Nonlocal divergence and gradient operators](nonlocal-divergence-and-gradient-operators.md)

## Sources

- [Q. Du, M. Gunzburger, R. B. Lehoucq and K. Zhou, *A Nonlocal Vector Calculus, Nonlocal Volume-Constrained Problems, and Nonlocal Balance Laws*, Math. Models Methods Appl. Sci. 23(3) (2013), 493–540](https://doi.org/10.1142/s0218202512500546), Sections 2.2 and 2.3, equations (2.7)–(2.18).
- [Q. Du, *Nonlocal Modeling, Analysis, and Computation*, CBMS-NSF Regional Conference Series in Applied Mathematics 94, SIAM, 2019](https://doi.org/10.1137/1.9781611975628), Chapter 1, Section 1.2.
