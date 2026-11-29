# Closed-form Lane–Emden solutions for n = 0, 1 and 5

The Lane–Emden equation has elementary solutions for three indices: $1 - \xi^2/6$ for $n = 0$, $\sin\xi/\xi$ for $n = 1$ and $(1 + \xi^2/3)^{-1/2}$ for $n = 5$, which has no zero but finite mass.

Let $\theta_n$ denote the solution of the [Lane–Emden equation](lane-emden-equation.md) $\xi^{-2}(\xi^2\theta')' = -\theta^n$, $\theta(0) = 1$, $\theta'(0) = 0$, and write $\omega_n = -\xi_1^2\theta_n'(\xi_1)$ at the first zero $\xi_1$ when there is one.

**Theorem.**

1. $n = 0$: $\theta_0(\xi) = 1 - \xi^2/6$, with first zero $\xi_1 = \sqrt6$ and $\omega_0 = 2\sqrt6$.
2. $n = 1$: $\theta_1(\xi) = \sin\xi/\xi$ (with $\theta_1(0) = 1$), with first zero $\xi_1 = \pi$ and $\omega_1 = \pi$.
3. $n = 5$: $\theta_5(\xi) = (1 + \xi^2/3)^{-1/2}$ is positive for all $\xi \ge 0$, and $-\xi^2\theta_5'(\xi) \to \sqrt3$ as $\xi \to \infty$: the model has infinite radius but finite mass.

Each function solves the equation on its interval of positivity and satisfies both central conditions; for $n = 0$ the equation reads $\xi^{-2}(\xi^2\theta')' = -1$ (uniform density). These values check numerical integrations, which give $\xi_1 \approx 6.89685$ for $n = 3$.

## Depends on

- [Lane–Emden equation of a polytropic star](lane-emden-equation.md)

## Proof depends on

- [Uniqueness of the regular central solution in the Lane–Emden first-zero theorem](lane-emden-first-zero-below-index-five.md): identifies each checked formula with $\theta_n$ throughout its interval of positivity.

## Expansion

Direct differentiation. For $n = 1$, $(\xi^2\theta_1')' = (\xi\cos\xi - \sin\xi)' = -\xi\sin\xi = -\xi^2\theta_1$, and $\theta_1'(\pi) = -1/\pi$. For $n = 5$, $\xi^2\theta_5' = -\tfrac{\xi^3}{3}(1 + \xi^2/3)^{-3/2}$ and its derivative is $-\xi^2(1 + \xi^2/3)^{-5/2} = -\xi^2\theta_5^5$; the limit follows from $(1 + \xi^2/3)^{3/2} \sim \xi^3/3^{3/2}$. Uniqueness of the solution of the singular initial-value problem, which identifies these functions with $\theta_n$, is part of the [first-zero page](lane-emden-first-zero-below-index-five.md).

## Sources

- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 1–4](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf), Eqs. (4.8)–(4.10) and Table 4.1.
