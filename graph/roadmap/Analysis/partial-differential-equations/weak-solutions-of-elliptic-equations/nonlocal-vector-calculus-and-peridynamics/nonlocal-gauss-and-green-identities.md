# Nonlocal Gauss divergence and Green identities

On a bounded domain $\Omega \subset \mathbb{R}^d$ with interaction collar $\Omega_{\mathcal{I}}$, the nonlocal divergence integral over $\Omega$ equals the nonlocal interaction-flux integral over $\Omega_{\mathcal{I}}$, yielding exact nonlocal integration by parts and first and second Green's identities.

Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded open set, let $\delta > 0$, let $\Omega_{\mathcal{I}}$ be the $\delta$-collar $\{y \notin \Omega : \operatorname{dist}(y, \Omega) < \delta\}$, and set $\widehat{\Omega} = \Omega \cup \Omega_{\mathcal{I}}$. Let $\boldsymbol{\alpha}$ be a measurable $\mathbb{R}^k$-valued kernel on $\mathbb{R}^d \times \mathbb{R}^d$ that is antisymmetric ($\boldsymbol{\alpha}(y, x) = -\boldsymbol{\alpha}(x, y)$), and supported in $|x - y| \le \delta$. Define the nonlocal interaction (flux) operator on $\Omega_{\mathcal{I}}$ by

$$
\mathcal{N}(\boldsymbol{\nu})(x) = -\int_{\widehat{\Omega}} \bigl(\boldsymbol{\nu}(x, y) + \boldsymbol{\nu}(y, x)\bigr) \cdot \boldsymbol{\alpha}(x, y)\,dy \qquad (x \in \Omega_{\mathcal{I}}).
$$

Assume all integrands below are integrable on $\widehat{\Omega} \times \widehat{\Omega}$, and let $\boldsymbol{\Theta}$ be a measurable $\mathbb{R}^{k \times k}$-valued tensor field on $\widehat{\Omega} \times \widehat{\Omega}$ that is symmetric in both arguments ($\boldsymbol{\Theta}(y, x) = \boldsymbol{\Theta}(x, y)$) and matrix-symmetric ($\boldsymbol{\Theta}^\top = \boldsymbol{\Theta}$).

**(1) Nonlocal Gauss divergence theorem.**

$$
\int_\Omega \mathcal{D}(\boldsymbol{\nu})(x)\,dx = \int_{\Omega_{\mathcal{I}}} \mathcal{N}(\boldsymbol{\nu})(x)\,dx.
$$

**(2) Nonlocal integration by parts.** For any scalar field $u : \widehat{\Omega} \to \mathbb{R}$,

$$
\int_\Omega u(x)\,\mathcal{D}(\boldsymbol{\nu})(x)\,dx - \int_{\widehat{\Omega}} \int_{\widehat{\Omega}} \mathcal{D}^*(u)(x, y) \cdot \boldsymbol{\nu}(x, y)\,dy\,dx = \int_{\Omega_{\mathcal{I}}} u(x)\,\mathcal{N}(\boldsymbol{\nu})(x)\,dx.
$$

**(3) Nonlocal first and second Green's identities.** Substituting $\boldsymbol{\nu} = \boldsymbol{\Theta}\mathcal{D}^* u$ gives for scalar fields $u, v : \widehat{\Omega} \to \mathbb{R}$:

$$
\int_\Omega v(x)\,\mathcal{D}\bigl(\boldsymbol{\Theta}\mathcal{D}^* u\bigr)(x)\,dx - \int_{\widehat{\Omega}} \int_{\widehat{\Omega}} \mathcal{D}^*(v)(x, y) \cdot \bigl(\boldsymbol{\Theta}(x, y)\mathcal{D}^*(u)(x, y)\bigr)\,dy\,dx = \int_{\Omega_{\mathcal{I}}} v(x)\,\mathcal{N}\bigl(\boldsymbol{\Theta}\mathcal{D}^* u\bigr)(x)\,dx,
$$

and subtracting the swapped identity with $u$ and $v$ exchanged gives the nonlocal second Green's identity:

$$
\int_\Omega \Bigl(u\,\mathcal{D}\bigl(\boldsymbol{\Theta}\mathcal{D}^* v\bigr) - v\,\mathcal{D}\bigl(\boldsymbol{\Theta}\mathcal{D}^* u\bigr)\Bigr)\,dx = \int_{\Omega_{\mathcal{I}}} \Bigl(u\,\mathcal{N}\bigl(\boldsymbol{\Theta}\mathcal{D}^* v\bigr) - v\,\mathcal{N}\bigl(\boldsymbol{\Theta}\mathcal{D}^* u\bigr)\Bigr)\,dx.
$$

## Depends on

- [Nonlocal divergence and gradient operators](nonlocal-divergence-and-gradient-operators.md)
- [Nonlocal energy space and volume-constrained subspace](../../../function-spaces/nonlocal-and-fractional-sobolev-spaces/nonlocal-energy-space-and-volume-constraints.md)

## Proof depends on

- [Nonlocal divergence and gradient operators](nonlocal-divergence-and-gradient-operators.md)
- [Nonlocal energy space and volume-constrained subspace](../../../function-spaces/nonlocal-and-fractional-sobolev-spaces/nonlocal-energy-space-and-volume-constraints.md)

## Sources

- [Q. Du, M. Gunzburger, R. B. Lehoucq and K. Zhou, *A Nonlocal Vector Calculus, Nonlocal Volume-Constrained Problems, and Nonlocal Balance Laws*, Math. Models Methods Appl. Sci. 23(3) (2013), 493–540](https://doi.org/10.1142/s0218202512500546), Section 3, Theorems 3.1, 3.2, and 3.3.
- [Q. Du, *Nonlocal Modeling, Analysis, and Computation*, CBMS-NSF Regional Conference Series in Applied Mathematics 94, SIAM, 2019](https://doi.org/10.1137/1.9781611975628), Chapter 1, Section 1.3.
