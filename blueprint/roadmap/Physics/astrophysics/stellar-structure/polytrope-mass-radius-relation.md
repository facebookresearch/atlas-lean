# Mass–radius relation of polytropes

A polytrope $P = K\rho^{1 + 1/n}$ with $0 < n < 5$ has radius $\alpha\xi_1$ and mass $4\pi\alpha^3\rho_c\omega_n$; eliminating the central density gives $K = N_nGM^{(n - 1)/n}R^{(3 - n)/n}$, so the radius is fixed by $K$ alone for $n = 1$ and the mass is fixed by $K$ alone for $n = 3$.

Let $0 < n < 5$, $K, G, \rho_c > 0$, let $\theta$ be the solution of the [Lane–Emden equation](lane-emden-equation.md) with [first zero](lane-emden-first-zero-below-index-five.md) $\xi_1$ and $\omega_n = -\xi_1^2\theta'(\xi_1) > 0$, and let $\alpha$ be the length scale $\alpha^2 = (n + 1)K\rho_c^{1/n - 1}/(4\pi G)$.

**Theorem.** Take the full regular polytrope with central density $\rho_c$, positive density in the interior and zero pressure at its surface (the first density zero). Its radius and mass are

$$
R = \alpha\xi_1, \qquad M = 4\pi\alpha^3\rho_c\,\omega_n, \qquad \frac{\rho_c}{\bar\rho} = \frac{\xi_1^3}{3\omega_n},
$$

where $\bar\rho = 3M/(4\pi R^3)$, and $M$, $R$ and $K$ satisfy

$$
K = N_n\,G\,M^{(n - 1)/n}R^{(3 - n)/n}, \qquad N_n = \frac{(4\pi)^{1/n}}{n + 1}\,\omega_n^{(1 - n)/n}\,\xi_1^{(n - 3)/n}.
$$

Consequently, at fixed $K$:

1. for $n = 1$, $R = \pi\sqrt{K/(2\pi G)}$ for every mass;
2. for $n = 3$, $M = 4\pi\omega_3\big(K/(\pi G)\big)^{3/2}$ for every central density;
3. for $n \ne 1, 3$, $R \propto M^{(1 - n)/(3 - n)}$; for $n = 3/2$, $R \propto M^{-1/3}$.

## Depends on

- [Lane–Emden equation of a polytropic star](lane-emden-equation.md)
- [Lane–Emden solutions have a first zero below index 5](lane-emden-first-zero-below-index-five.md)

## Proof depends on

- [Lane–Emden equation of a polytropic star](lane-emden-equation.md)
- [Lane–Emden solutions have a first zero below index 5](lane-emden-first-zero-below-index-five.md)
- [Closed-form Lane–Emden solutions](lane-emden-exact-solutions.md): the first zero at index $1$ is $\pi$, fixing the coefficient in the index-one radius.

## Expansion

The radius is where $\rho = \rho_c\theta^n$ first vanishes. The mass formula is $m(\alpha\xi) = -4\pi\alpha^3\rho_c\xi^2\theta'(\xi)$ at $\xi = \xi_1$. Eliminate $\rho_c$ between $R = \alpha\xi_1$ and $M = 4\pi\alpha^3\rho_c\omega_n$ using $\alpha^2 \propto K\rho_c^{(1 - n)/n}$. For $n = 3$, $\alpha^3 = (K/(\pi G))^{3/2}\rho_c^{-1}$ and $\rho_c$ cancels; for $n = 1$, $\alpha^2 = K/(2\pi G)$ and $\xi_1 = \pi$.

## Sources

- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 1–4](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf), Eqs. (4.11)–(4.16), (4.21) and Table 4.1.
- MIT OpenCourseWare, 8.284 *Modern Astrophysics*, Spring 2006, [readings by session](https://ocw.mit.edu/courses/8-284-modern-astrophysics-spring-2006/pages/readings/), session 6 (mass–radius relation) and session 9 (polytropic stars).
