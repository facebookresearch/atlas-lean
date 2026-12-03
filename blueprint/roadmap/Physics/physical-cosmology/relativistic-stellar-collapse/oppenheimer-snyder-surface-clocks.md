# Comoving and Schwarzschild clocks on the Oppenheimer–Snyder surface

On the surface of Oppenheimer–Snyder dust, comoving proper time to reach the areal radius $2M$ is finite, while the Schwarzschild time of the exterior chart diverges along the way. Light the surface sends to distant observers is redshifted without bound, with late-time e-folding time $4M$.

Use [the Oppenheimer–Snyder model](oppenheimer-snyder-dust-collapse.md) with mass $M > 0$, comoving radius $R_b > 2M$, collapse time $\tau_c$ and surface areal radius $r_b(\tau) = R_b(1 - \tau/\tau_c)^{2/3}$, in units $G = c = 1$. In the exterior chart $(t, r)$, $r > 2M$, of [the Schwarzschild metric](../black-holes/schwarzschild-metric.md), put $r^\ast = r + 2M\ln(r/2M - 1)$, $u = t - r^\ast$, and for $r > 2M$

$$
T(r) = -2M\Big[\frac23\Big(\frac{r}{2M}\Big)^{3/2} + 2\Big(\frac{r}{2M}\Big)^{1/2} + \ln\frac{\sqrt{r/2M} - 1}{\sqrt{r/2M} + 1}\Big].
$$

1. $r_b$ is strictly decreasing, and $r_b(\tau_H) = 2M$ exactly at $\tau_H = \tau_c\big(1 - (2M/R_b)^{3/2}\big)$, with $\tau_c - \tau_H = 4M/3$. The dust density there is finite, $\rho(\tau_H) = 3/(32\pi M^2)$.
2. For $\tau < \tau_H$ the surface lies in the exterior chart, and its Schwarzschild time is $t_b(\tau) = t_\ast + T(r_b(\tau))$ for a constant $t_\ast$. $t_b$ is strictly increasing, and $t_b(\tau) = -2M\ln\big(r_b(\tau) - 2M\big) + O(1) \to +\infty$ as $\tau \to \tau_H^-$.
3. The surface events with $\tau_H \le \tau < \tau_c$ are not points of the exterior chart: in Kruskal–Szekeres coordinates the surface crosses the future horizon $U = 0$ at a finite value of $V$ when $\tau = \tau_H$, and continues into the region $0 < r < 2M$. Statements about these events are made in comoving time $\tau$, never in exterior Schwarzschild time $t$.
4. A radially outgoing light ray emitted from the surface at proper time $\tau < \tau_H$ reaches static observers at every $r > r_b(\tau)$, at retarded time $u_b(\tau) = t_b(\tau) - r^\ast(r_b(\tau))$. For observers at large $r$ the ratio of emitted to received frequency is $1 + z = du_b/d\tau$; it tends to $+\infty$ as $\tau \to \tau_H^-$, and $d\ln(1 + z)/du_b \to 1/(4M)$ as $u_b \to \infty$. A static observer at finite $r$ receives the ratio $(1 - 2M/r)^{1/2}\,du_b/d\tau$, with the same divergence and the same rate.

In SI units the e-folding time of part 4 is $4GM/c^3$, about $20$ microseconds for one solar mass, and $\tau_c = (6\pi G\rho_0)^{-1/2}$ for initial density $\rho_0 = \rho(0)$.

## Depends on

- [Oppenheimer–Snyder model of homogeneous dust collapse](oppenheimer-snyder-dust-collapse.md)
- [Schwarzschild metric](../black-holes/schwarzschild-metric.md)
- [Kruskal–Szekeres coordinates](../black-holes/kruskal-szekeres-coordinates.md)

## Proof depends on

- [Oppenheimer–Snyder model of homogeneous dust collapse](oppenheimer-snyder-dust-collapse.md)
- [Schwarzschild metric](../black-holes/schwarzschild-metric.md)
- [Kruskal–Szekeres coordinates](../black-holes/kruskal-szekeres-coordinates.md)
- [Proper time and freely falling test particles](../general-relativity-foundations/geodesic-motion-proper-time.md)

## Expansion

Part 1 is algebra on $r_b(\tau)$ and $\rho = 3M/(4\pi r_b^3)$. Part 2: along the geodesic with $E = 1$, $dt/d\tau = (1 - 2M/r)^{-1}$ and $dr/d\tau = -(2M/r)^{1/2}$, so $dt/dr = -(r/2M)^{1/2}(1 - 2M/r)^{-1}$, whose antiderivative is $T$; the logarithm gives the divergence. Part 3 uses $U = -e^{-u/4M}$, $V = e^{v/4M}$ with $v = t + r^\ast$: along the surface $v$ stays bounded as $\tau \to \tau_H$ while $u \to \infty$. Part 4: the observer's proper time at large $r$ is $t$, so the frequency ratio is the derivative of emission proper time with respect to arrival retarded time; near $\tau_H$, $u_b = -4M\ln(\tau_H - \tau) + O(1)$, which gives the rate $1/(4M)$, the surface gravity of the horizon. Equivalently, Blau's Eq. (26.66) gives $1 + z \approx 2E/(1 - 2M/r_b)$ for an outgoing ray from an infalling emitter with $E = 1$ near the horizon, so $1 + z \propto (r_b - 2M)^{-1}$; with $u_b = t_b - r^\ast(r_b) = -4M\ln(r_b - 2M) + O(1)$ from part 2 and the definition of $r^\ast$, this is $1 + z \propto e^{u_b/4M}$. Blau writes the same growth as $e^{t/2m}$ in the emitter's Schwarzschild time $t_b$, which is half of $u_b$ to leading order.

The paper derives these clock statements qualitatively in its Section I (the slowing factor $1 - r_0/r_b$, the reddening, the narrowing escape cone) and confirms them from the explicit solution in Section II. Its closing estimate gives "about a day" for an initial density of one gram per cubic centimetre; the formula $\tau_c = (6\pi G\rho_0)^{-1/2}$ for the model it solves gives about $890$ s for that density. The formula is the statement here, not the quoted figure.

Part 3 is the precise form of the paper's remark that an external observer sees the star "asymptotically shrinking to its gravitational radius": exterior Schwarzschild time stops being a usable clock at the horizon, so no event at or inside $r = 2M$, including the final stage $\tau \to \tau_c$ where the dust density grows without bound, is assigned a Schwarzschild time.

## Sources

- J. R. Oppenheimer and H. Snyder, "On Continued Gravitational Contraction", *Physical Review* 56 (1939), 455–459, abstract, Section I, and Section II, Eqs. (33)–(37). [doi:10.1103/PhysRev.56.455](https://doi.org/10.1103/PhysRev.56.455)
- M. Blau, [*Lecture Notes on General Relativity*](http://www.blau.itp.unibe.ch/newlecturesGR.pdf), University of Bern (version of 24 November 2026), §26.5, Eqs. (26.47)–(26.49) and (26.61)–(26.67) (redshift of light from a static or freely falling emitter near $r = 2m$; for an outgoing ray from an infalling emitter $1 + z \approx 2E/f(r)$), and §29.3, item 4 (the exponentially growing redshift seen by an outside observer of a collapsing star).
- Y. Kanai, M. Siino and A. Hosoya, "Gravitational collapse in Painlevé–Gullstrand coordinates", *Progress of Theoretical Physics* 125 (2011), 1053–1065, arXiv:1008.0470v1, Section III C (the surface crossing $r = 2M$ at comoving time $4M/3$ before the end of collapse). [arXiv:1008.0470v1](https://arxiv.org/abs/1008.0470v1)
