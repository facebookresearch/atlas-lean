# Lane–Emden equation of a polytropic star

A self-gravitating sphere obeying the polytropic law $P = K\rho^{1 + 1/n}$ is in hydrostatic equilibrium exactly when its scaled density $\theta = (\rho/\rho_c)^{1/n}$ solves the Lane–Emden equation $\theta'' + (2/\xi)\theta' + \theta^n = 0$ with $\theta(0) = 1$, $\theta'(0) = 0$.

Let $n > 0$, $K > 0$, $G > 0$ and $\rho_c > 0$. Define the length scale $\alpha > 0$ by

$$
\alpha^2 = \frac{(n + 1)K\rho_c^{1/n - 1}}{4\pi G}.
$$

**Theorem.** Let $\theta : [0, \xi_1) \to (0, \infty)$ be twice continuously differentiable on $(0, \xi_1)$ and continuously differentiable on $[0, \xi_1)$, and set $\rho(r) = \rho_c\,\theta(r/\alpha)^n$, $P(r) = K\rho(r)^{1 + 1/n}$, $m(r) = \int_0^r 4\pi s^2\rho(s)\,ds$ for $0 \le r < \alpha\xi_1$. Then $P$ and $\rho$ satisfy hydrostatic equilibrium $dP/dr = -Gm\rho/r^2$ with $\rho(0) = \rho_c$ and $\rho'(0) = 0$ if and only if

$$
\frac{1}{\xi^2}\frac{d}{d\xi}\Big(\xi^2\frac{d\theta}{d\xi}\Big) = -\theta^n \quad (0 < \xi < \xi_1), \qquad \theta(0) = 1, \quad \theta'(0) = 0.
$$

In that case $m(\alpha\xi) = -4\pi\alpha^3\rho_c\,\xi^2\theta'(\xi)$.

The density and the mass depend on $K$, $\rho_c$ and $G$ only through the scales $\alpha$ and $\rho_c$, and the pressure also carries the scale $K\rho_c^{1 + 1/n}$: one solution $\theta$ of the dimensionless problem describes the whole family of polytropes of index $n$. The equation of state is mechanical only; it ties pressure to density without reference to temperature.

## Expansion

Hydrostatic equilibrium is equivalent to $r^2\rho^{-1}\,dP/dr = -Gm$; differentiating and using $dm/dr = 4\pi r^2\rho$ gives $\frac{1}{r^2}\frac{d}{dr}\big(\frac{r^2}{\rho}\frac{dP}{dr}\big) = -4\pi G\rho$, with the boundary value $r^2\rho^{-1}dP/dr \to 0$ at the centre recovering $m(0) = 0$. Substituting $\rho = \rho_c\theta^n$, $P = K\rho_c^{1 + 1/n}\theta^{n + 1}$ gives $\rho^{-1}dP/dr = (n + 1)K\rho_c^{1/n}\,d\theta/dr$, and $r = \alpha\xi$ turns the equation into the stated one. The mass formula integrates $\xi^2\theta^n = -(\xi^2\theta')'$.

## Sources

- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 1–4](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf), Section 4.1, Eqs. (4.1)–(4.7) (the equation) and Eq. (4.12) (the mass formula).
- MIT OpenCourseWare, 8.284 *Modern Astrophysics*, Spring 2006, [readings by session](https://ocw.mit.edu/courses/8-284-modern-astrophysics-spring-2006/pages/readings/), sessions 9 (polytropic stars) and 11 (application of the Lane–Emden solution).
