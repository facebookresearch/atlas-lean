# Kerr metric in Boyer–Lindquist coordinates

**Definition.** The Kerr metric with mass $M > 0$ and rotation parameter $a$ is the stationary, axisymmetric Lorentzian metric written in Boyer–Lindquist coordinates $(t, r, \theta, \phi)$ with $\Sigma = r^2 + a^2 \cos^2\theta$ and $\Delta = r^2 - 2Mr + a^2$; its angular momentum is $J = aM$.

Conventions: units $G = c = 1$, signature $(-, +, +, +)$, $M > 0$, $a \in \mathbb{R}$. The chart is $t \in \mathbb{R}$, $r \in \mathbb{R}$, $\theta \in (0, \pi)$, $\phi \in \mathbb{R}/2\pi\mathbb{Z}$, restricted to the open set where $\Sigma \neq 0$ and $\Delta \neq 0$. On it

$$
g = -\Big(1 - \frac{2Mr}{\Sigma}\Big) dt^2 - \frac{4 M a r \sin^2\theta}{\Sigma}\, dt\, d\phi + \frac{\Sigma}{\Delta}\, dr^2 + \Sigma\, d\theta^2 + \Big(r^2 + a^2 + \frac{2 M a^2 r \sin^2\theta}{\Sigma}\Big) \sin^2\theta\, d\phi^2 .
$$

Further conventions fixed by this page:

1. $\partial_t$ and $\partial_\phi$ are Killing fields; $a > 0$ means rotation in the direction of increasing $\phi$, and $a \mapsto -a$ together with $\phi \mapsto -\phi$ leaves $g$ unchanged.
2. For $a \neq 0$, $\Sigma = 0$ exactly at $r = 0$, $\theta = \pi/2$ (the ring singularity); for $a = 0$, $\Sigma = r^2$ vanishes at $r = 0$ for every $\theta$. For $a \neq 0$ the zeros of $\Delta$ ($r = M \pm \sqrt{M^2 - a^2}$ when $|a| \le M$; none when $|a| > M$) are coordinate singularities of this chart, treated on [horizons and extremality](kerr-horizons-and-extremality.md); for $a = 0$, $\Delta = r(r - 2M)$, its zero $r = 2M$ is a coordinate singularity and its zero $r = 0$ is the Schwarzschild curvature singularity, where the Kretschmann scalar $48M^2/r^6$ diverges.

## Depends on

None.

## Proof depends on

None.

## Expansion

Direct computation gives the identities used by the other pages of this topic: $g(dr, dr) = g^{rr} = \Delta/\Sigma$, $g_{\phi\phi} = \big((r^2 + a^2)^2 - a^2 \Delta \sin^2\theta\big)\sin^2\theta / \Sigma$, and $g_{t\phi}^2 - g_{tt}\, g_{\phi\phi} = \Delta \sin^2\theta$. Kerr found the metric as a vacuum solution, $\mathrm{Ric} = 0$ (the Einstein equation with zero stress-energy and $\Lambda = 0$), and Boyer and Lindquist introduced these coordinates; that the metric is Ricci-flat is a separate theorem, whose proof needs the curvature of a Lorentzian metric. For $a = 0$ the formula reduces to the [Schwarzschild metric](../black-holes/schwarzschild-metric.md) of mass $M$, and for $M = 0$ (excluded here) to flat space in oblate spheroidal coordinates; these comparisons are not part of the definition. Model assumptions: an isolated, uncharged, stationary rotating body in vacuum with zero cosmological constant. Using Kerr for astrophysical black holes rests on the black-hole uniqueness theorems and their hypotheses (connected horizon, analyticity or non-degeneracy, vacuum), which are research inputs, not claims of this page.

## Sources

- R. P. Kerr, "Gravitational field of a spinning mass as an example of algebraically special metrics", Physical Review Letters 11 (1963), 237–238. https://doi.org/10.1103/PhysRevLett.11.237
- R. H. Boyer and R. W. Lindquist, "Maximal analytic extension of the Kerr metric", Journal of Mathematical Physics 8 (1967), 265–281. https://doi.org/10.1063/1.1705193
- S. A. Teukolsky, "The Kerr metric", Classical and Quantum Gravity 32 (2015), 124006; arXiv:1410.2130v2, §2, Eq. (2.7) and the paragraph after it: the metric in these coordinates, and its singularity at $\Delta = 0$ as a coordinate singularity, since the ingoing Eddington–Finkelstein form (2.1) is regular there. https://doi.org/10.1088/0264-9381/32/12/124006
- D. Tong, [*General Relativity*](https://www.damtp.cam.ac.uk/user/tong/gr/gr.pdf), Cambridge Part III lecture notes (2019), §6.1.2, Eq. (6.3) (the Schwarzschild Kretschmann scalar $48G^2M^2/r^6$), and §6.3.2 (the zeros $r_\pm$ of $\Delta$ as coordinate singularities, removed by the Kerr coordinates (6.29)).
