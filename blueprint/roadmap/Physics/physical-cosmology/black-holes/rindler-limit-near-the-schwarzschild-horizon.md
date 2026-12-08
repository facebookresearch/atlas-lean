# Rindler limit near the Schwarzschild horizon

Measured by proper radial distance $\rho$ from the horizon, the time–radius part of the Schwarzschild metric is $-(\rho/4M)^2 dt^2 + d\rho^2$ up to relative corrections of order $\rho^2/M^2$. Near the horizon a black hole looks like a Rindler wedge whose boost time is $t/(4M)$.

Use [the Schwarzschild metric](schwarzschild-metric.md) of mass $M > 0$ in geometric units. For $r > 2M$ let

$$
\rho(r) = \int_{2M}^{r} \Big(1 - \frac{2M}{s}\Big)^{-1/2} ds = \sqrt{r(r - 2M)} + 2M \ln\frac{\sqrt{r} + \sqrt{r - 2M}}{\sqrt{2M}} ,
$$

the proper distance from the horizon along a radial line of constant $t$.

1. $\rho$ is an increasing $C^\infty$ bijection from $(2M, \infty)$ onto $(0, \infty)$, and $r - 2M = \rho^2/(8M) + O(\rho^4/M^3)$ as $\rho \to 0$.
2. As $\rho \to 0$, $1 - 2M/r = (\rho/4M)^2 \big(1 + O(\rho^2/M^2)\big)$.
3. In the coordinates $(\omega, \rho, \theta, \varphi)$ with $\omega = t/(4M)$ the metric is

    $$
    g = -\rho^2 \big(1 + O(\rho^2/M^2)\big)\, d\omega^2 + d\rho^2 + \big(4M^2 + O(\rho^2)\big)\, d\Omega^2 ,
    $$

    so on a region $\rho \le \rho_0 \ll M$ and over a patch of the sphere of size $\ll M$ it agrees with the [Rindler metric](../../classical-mechanics/special-relativity/rindler-coordinates-of-uniform-acceleration.md) $-\rho^2 d\eta^2 + d\rho^2 + dy^2 + dz^2$ (with $c = 1$, $\eta = \omega$, and $(y, z)$ normal coordinates on a patch of the sphere of radius $2M$ of diameter $\ell$): the $d\omega^2$ coefficient has relative error $O(\rho_0^2/M^2)$ and the transverse part relative error $O((\rho_0^2 + \ell^2)/M^2)$.

4. A static observer at fixed $\rho$ has proper acceleration $\rho^{-1}(1 + O(\rho^2/M^2))$, and the surface gravity of the horizon, the limit of that acceleration times the redshift factor $\sqrt{1 - 2M/r}$, is $\kappa = 1/(4M)$.

In SI units $\kappa = c^4/(4GM)$ as an acceleration, and $\omega = c^3 t/(4GM)$.

## Depends on

- [Schwarzschild metric](schwarzschild-metric.md): the metric being approximated
- [Rindler coordinates of a uniformly accelerated frame](../../classical-mechanics/special-relativity/rindler-coordinates-of-uniform-acceleration.md): the limiting form of the metric

## Proof depends on

- [Schwarzschild metric](schwarzschild-metric.md): the metric components used in the expansions

## Expansion

Part 1: the integrand is positive and behaves like $\sqrt{2M/(s - 2M)}$ near $s = 2M$, so $\rho \approx 2\sqrt{2M(r - 2M)}$; differentiating the closed form recovers the integrand. Part 2 follows from $1 - 2M/r = (r - 2M)/r$ and part 1. Part 3 rewrites $dr = \sqrt{1 - 2M/r}\, d\rho$ and substitutes. Its transverse error comes from two factors. First, $r^2 = 4M^2 + \rho^2/2 + O(\rho^4/M^2)$ by part 1, a relative error $O(\rho_0^2/M^2)$. Second, in geodesic polar coordinates $(\sigma, \phi)$ about a point of the sphere of radius $R = 2M$, the round metric is $d\sigma^2 + R^2\sin^2(\sigma/R)\, d\phi^2 = d\sigma^2 + \sigma^2\,\mathrm{sinc}^2(\sigma/R)\, d\phi^2$ with $\mathrm{sinc}\, x = (\sin x)/x$, and $\mathrm{sinc}^2 x = 1 - x^2/3 + O(x^4)$; so in the normal coordinates $(y, z) = (\sigma\cos\phi, \sigma\sin\phi)$ the metric differs from $dy^2 + dz^2$ by a relative amount $O(\sigma^2/R^2) = O(\ell^2/M^2)$ on a patch of diameter $\ell$. Together these give $O((\rho_0^2 + \ell^2)/M^2)$. Part 4: the acceleration of the static worldline is $|\nabla \ln \sqrt{-g_{tt}}| = (M/r^2)(1 - 2M/r)^{-1/2}$, and multiplying by $\sqrt{1 - 2M/r}$ gives $M/r^2 \to 1/(4M)$. The identification $\eta = \kappa t$ matches the regular Euclidean period $2\pi/\kappa = 8\pi M$ of the [Euclidean Schwarzschild section](euclidean-schwarzschild-periodicity.md).

## Sources

- M. Blau, [*Lecture Notes on General Relativity*](http://www.blau.itp.unibe.ch/newlecturesGR.pdf), University of Bern (version of 24 November 2026), §26.6, Eqs. (26.69)–(26.79): the proper radial distance $\rho = \sqrt{8m(r - 2m)}$ near the horizon, the boost time $\eta = t/4m$, and the Rindler form $-\rho^2 d\eta^2 + d\rho^2 + (2m)^2 d\Omega^2$ with a small angular patch approximated by flat coordinates.
- D. Harlow, "Jerusalem lectures on black holes and quantum information", Reviews of Modern Physics 88 (2016), 015002; [arXiv:1409.1231v5](https://arxiv.org/abs/1409.1231v5), §3.4, Eq. (3.26) (the right Rindler wedge; in the units of that equation, $\rho=e^{\xi_R}$ and $\eta=\tau_R$ give the radial distance and boost time used here), and §4.1, Eqs. (4.2)–(4.5) (in units $r_s = 2M = 1$, the near-horizon Schwarzschild metric matches the Rindler wedge with Schwarzschild time $t$ equal to twice the Rindler time, that is boost time $t/(2r_s) = t/(4M)$).
- W. Rindler, "Kruskal Space and the Uniformly Accelerated Frame", *American Journal of Physics* 34 (1966), 1174–1178. [doi:10.1119/1.1972547](https://doi.org/10.1119/1.1972547)
- L. Susskind and A. Cabannes, *General Relativity: The Theoretical Minimum*, Basic Books, New York, 2023, ISBN 978-1-5416-0177-2, Lecture 7 (falling into a black hole; the near-horizon region). [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind, The Theoretical Minimum, General Relativity (Fall 2012), lecture 7, "Falling in to a black hole". [lecture page](https://theoreticalminimum.com/courses/general-relativity/2012/fall/lecture-7)
