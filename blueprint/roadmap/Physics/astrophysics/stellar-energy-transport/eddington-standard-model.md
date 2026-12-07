# Eddington's standard model and the quartic for the gas-pressure fraction

If the ratio $\beta$ of gas pressure to total pressure is the same in every layer, the star is an $n = 3$ polytrope, and its mass determines $\beta$ uniquely through Eddington's quartic $(1 - \beta)/\beta^4 = C\mu^4M^2$.

Let a star consist of an ideal gas with constant mean molecular weight $\mu > 0$ mixed with blackbody radiation, $P = P_{\mathrm{gas}} + P_{\mathrm{rad}}$ with $P_{\mathrm{gas}} = \frac{\mathcal R}{\mu}\rho T$ ($\mathcal R = k_B/m_u$) and $P_{\mathrm{rad}} = \frac{a}{3}T^4$, in Newtonian hydrostatic equilibrium on $0 < r < R$. The star has a regular centre ($\rho$ continuous on $[0, R)$ with $\rho(0) > 0$, and $P$ continuously differentiable on $[0, R)$), the density is positive on $[0, R)$, and the surface pressure is zero, $P(r) \to 0$ as $r \to R$, so that $R$ is the first zero of the pressure. Suppose $P_{\mathrm{gas}} = \beta P$ throughout, with a constant $\beta \in (0, 1)$.

**Theorem.**

1. $P = K(\beta)\rho^{4/3}$ with

    $$
    K(\beta) = \Big(\frac{3\mathcal R^4}{a\mu^4}\cdot\frac{1 - \beta}{\beta^4}\Big)^{1/3},
    $$

    so the star is a polytrope of index $3$, extending to the first zero $\xi_1$ of the $n = 3$ Lane–Emden solution.

2. Its mass is the [$n = 3$ polytropic mass](../stellar-structure/polytrope-mass-radius-relation.md) for $K(\beta)$, equivalently

    $$
    \frac{1 - \beta}{\beta^4} = \frac{\pi G^3a\,\mu^4}{48\,\omega_3^2\,\mathcal R^4}\,M^2,
    $$

    with $\omega_3 = -\xi_1^2\theta'(\xi_1)$ for $n = 3$.

3. For every $M > 0$ this equation has exactly one solution $\beta \in (0, 1)$, which decreases strictly from $1$ to $0$ as $\mu^2M$ increases from $0$ to $\infty$.

Numerically the right-hand side is $0.00299\,\mu^4(M/M_\odot)^2$. With $\mu = 0.61$ this gives $1 - \beta \approx 4 \times 10^{-4}$ for one solar mass, $1 - \beta \approx 0.04$ at $10\,M_\odot$ and $1 - \beta \approx 0.28$ at $50\,M_\odot$ in this model.

## Depends on

- [Lane–Emden solutions have a first zero below index 5](../stellar-structure/lane-emden-first-zero-below-index-five.md)
- [Mass–radius relation of polytropes](../stellar-structure/polytrope-mass-radius-relation.md)

## Proof depends on

- [Lane–Emden equation of a polytropic star](../stellar-structure/lane-emden-equation.md)
- [Lane–Emden solutions have a first zero below index 5](../stellar-structure/lane-emden-first-zero-below-index-five.md)
- [Mass–radius relation of polytropes](../stellar-structure/polytrope-mass-radius-relation.md)

## Expansion

From $P_{\mathrm{rad}} = (1 - \beta)P$, $T^4 = 3(1 - \beta)P/a$; from $P_{\mathrm{gas}} = \beta P$, $T = \beta\mu P/(\mathcal R\rho)$. Eliminating $T$ gives $P^3 = \frac{3\mathcal R^4(1 - \beta)}{a\mu^4\beta^4}\rho^4$. Squaring $M = 4\pi\omega_3(K/(\pi G))^{3/2}$ gives $M^2 = 16\omega_3^2K^3/(\pi G^3)$, and substituting $K^3$ gives part 2. The zero surface pressure is what makes the radius $\alpha\xi_1$: a configuration cut off at $\xi_b < \xi_1$ and held by a positive surface pressure satisfies the other hypotheses but has a smaller mass. Part 3: $\beta \mapsto (1 - \beta)/\beta^4$ is continuous and strictly decreasing on $(0, 1)$ from $+\infty$ to $0$.

## Sources

- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 1–4](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf), §4.2.2, Eqs. (4.23)–(4.25), and Exercise 4.4(b), Eq. (4.27) together with Eq. (4.21). The numerical coefficient above is evaluated from the quartic, not an observed stellar quantity.
- A. S. Eddington, *The Internal Constitution of the Stars*, Cambridge University Press (1926), Chapter VI.
