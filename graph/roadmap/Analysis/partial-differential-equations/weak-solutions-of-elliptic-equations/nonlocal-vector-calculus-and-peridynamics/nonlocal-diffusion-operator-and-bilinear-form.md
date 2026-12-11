# Nonlocal diffusion operator and energy bilinear form

Composing the nonlocal divergence and gradient with a symmetric positive-semidefinite conductivity tensor $\boldsymbol{\Theta}$ yields the nonlocal diffusion operator $\mathcal{L}_\delta = -\mathcal{D}(\boldsymbol{\Theta}\mathcal{D}^*)$ and its symmetric Dirichlet bilinear form $B_\delta(u, v)$.

Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded open set, let $\delta > 0$, and let $\widehat{\Omega} = \Omega \cup \Omega_{\mathcal{I}}$. Let $\boldsymbol{\alpha}$ be a measurable $\mathbb{R}^k$-valued antisymmetric kernel on $\widehat{\Omega} \times \widehat{\Omega}$ supported in $|x - y| \le \delta$, and let $\boldsymbol{\Theta}$ be a measurable symmetric positive-semidefinite $\mathbb{R}^{k \times k}$-valued tensor field on $\widehat{\Omega} \times \widehat{\Omega}$ with $\boldsymbol{\Theta}(y, x) = \boldsymbol{\Theta}(x, y)$. Define the symmetric nonnegative diffusion kernel

$$
\gamma_\delta(x, y) = \boldsymbol{\alpha}(x, y) \cdot \bigl(\boldsymbol{\Theta}(x, y)\boldsymbol{\alpha}(x, y)\bigr) \ge 0.
$$

**(1) Nonlocal diffusion operator.** The linear nonlocal diffusion operator $\mathcal{L}_\delta = -\mathcal{D}(\boldsymbol{\Theta}\mathcal{D}^*)$ (the nonlocal analogue of $+\Delta$) acts on $x \in \Omega$ by

$$
\mathcal{L}_\delta u(x) = -\mathcal{D}\bigl(\boldsymbol{\Theta}\mathcal{D}^* u\bigr)(x) = 2 \int_{\widehat{\Omega}} \bigl(u(y) - u(x)\bigr)\,\gamma_\delta(x, y)\,dy,
$$

and its negative $-\mathcal{L}_\delta u$ (the nonlocal analogue of $-\Delta$) acts by

$$
(-\mathcal{L}_\delta u)(x) = 2 \int_{\widehat{\Omega}} \bigl(u(x) - u(y)\bigr)\,\gamma_\delta(x, y)\,dy.
$$

**(2) Nonlocal Dirichlet bilinear form.** For $u, v \in V_\delta(\widehat{\Omega})$, the symmetric nonlocal energy bilinear form is

$$
B_\delta(u, v) = \int_{\widehat{\Omega}} \int_{\widehat{\Omega}} \mathcal{D}^*(v)(x, y) \cdot \bigl(\boldsymbol{\Theta}(x, y)\mathcal{D}^*(u)(x, y)\bigr)\,dy\,dx = \int_{\widehat{\Omega}} \int_{\widehat{\Omega}} \bigl(u(y) - u(x)\bigr)\bigl(v(y) - v(x)\bigr)\,\gamma_\delta(x, y)\,dy\,dx.
$$

By the nonlocal first Green's identity, whenever $v = 0$ a.e. on $\Omega_{\mathcal{I}}$ and the integrals converge, $\int_\Omega (-\mathcal{L}_\delta u)(x)\,v(x)\,dx = B_\delta(u, v)$, and $B_\delta(u, u) = |u|_{V_\delta(\widehat{\Omega})}^2 \ge 0$.

## Depends on

- [Nonlocal divergence and gradient operators](nonlocal-divergence-and-gradient-operators.md)
- [Nonlocal Gauss divergence and Green identities](nonlocal-gauss-and-green-identities.md)
- [Nonlocal energy space and volume-constrained subspace](../../../function-spaces/nonlocal-and-fractional-sobolev-spaces/nonlocal-energy-space-and-volume-constraints.md)

## Proof depends on

- [Nonlocal Gauss divergence and Green identities](nonlocal-gauss-and-green-identities.md)

## Sources

- [Q. Du, M. Gunzburger, R. B. Lehoucq and K. Zhou, *Analysis and Approximation of Nonlocal Diffusion Problems with Volume Constraints*, SIAM Review 54(4) (2012), 667–696](https://doi.org/10.1137/110833294), Sections 2.1 and 3.
- [Q. Du, M. Gunzburger, R. B. Lehoucq and K. Zhou, *A Nonlocal Vector Calculus, Nonlocal Volume-Constrained Problems, and Nonlocal Balance Laws*, Math. Models Methods Appl. Sci. 23(3) (2013), 493–540](https://doi.org/10.1142/s0218202512500546), Section 2.4 and Section 4.
