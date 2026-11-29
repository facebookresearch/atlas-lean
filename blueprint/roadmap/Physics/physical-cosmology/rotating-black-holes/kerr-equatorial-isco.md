# Innermost stable circular orbit around a Kerr black hole

**Theorem (Bardeen, Press and Teukolsky).** For a Kerr black hole with $0 \le a < M$, equatorial circular geodesics are radially stable exactly when $r^2 - 6Mr \pm 8a\sqrt{Mr} - 3a^2 > 0$ and marginally stable when it vanishes, with the upper sign for prograde orbits. The innermost stable orbit decreases from $6M$ at $a = 0$ toward $M$ (prograde) and increases toward $9M$ (retrograde) as $a \to M$.

Setting: the Kerr metric of [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md) with $0 \le a < M$ (the case $a < 0$ follows by $\phi \mapsto -\phi$), the exterior $r > r_+$ of [horizons and extremality](kerr-horizons-and-extremality.md), and future-directed timelike geodesics in the equatorial plane $\theta = \pi/2$ with constant $r$. Upper signs refer to prograde orbits ($d\phi/dt > 0$, co-rotating with the hole), lower signs to retrograde ones. Put $\chi = a/M$.

1. Such an orbit has angular velocity $\Omega = d\phi/dt = \pm M^{1/2}/(r^{3/2} \pm a M^{1/2})$.
2. It exists iff $r^{3/2} - 3Mr^{1/2} \pm 2aM^{1/2} > 0$, that is, iff $r$ exceeds the circular photon orbit radius $r_{\mathrm{ph}} = 2M\big(1 + \cos(\tfrac23 \arccos(\mp\chi))\big)$. Its energy per unit rest mass is

    $$
    \tilde E = \frac{r^{3/2} - 2Mr^{1/2} \pm a M^{1/2}}{r^{3/4}\big(r^{3/2} - 3Mr^{1/2} \pm 2aM^{1/2}\big)^{1/2}} .
    $$

3. It is stable against radial perturbations iff $r^2 - 6Mr \pm 8a\sqrt{Mr} - 3a^2 > 0$, marginally stable iff this quantity is $0$, and unstable iff it is negative. The marginally stable radius, the inner boundary of the stable orbits (the innermost stable circular orbit), is

    $$
    r_{\mathrm{ms}} = M\Big(3 + Z_2 \mp \sqrt{(3 - Z_1)(3 + Z_1 + 2Z_2)}\Big),
    $$

    with $Z_1 = 1 + (1 - \chi^2)^{1/3}\big((1 + \chi)^{1/3} + (1 - \chi)^{1/3}\big)$ and $Z_2 = \sqrt{3\chi^2 + Z_1^2}$, and there $\tilde E = \sqrt{1 - 2M/(3 r_{\mathrm{ms}})}$.

4. Endpoints: $r_{\mathrm{ms}} = 6M$ for $\chi = 0$; as $\chi \to 1^-$, $r_{\mathrm{ms}} \to M$ (prograde) and $r_{\mathrm{ms}} \to 9M$ (retrograde). The binding energy $1 - \tilde E$ at $r_{\mathrm{ms}}$ is $1 - \sqrt{8/9} \approx 5.7\%$ at $\chi = 0$ and tends to $1 - 1/\sqrt 3 \approx 42\%$ (prograde) and $1 - \sqrt{25/27} \approx 3.8\%$ (retrograde) as $\chi \to 1^-$.

## Depends on

- [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md)
- [Horizons and extremality of the Kerr metric](kerr-horizons-and-extremality.md)
- [Proper time and freely falling test particles](../general-relativity-foundations/geodesic-motion-proper-time.md)

## Proof depends on

- [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md)
- [Proper time and freely falling test particles](../general-relativity-foundations/geodesic-motion-proper-time.md)

## Expansion

This node is to be broken down. A good expansion adds pages for: conserved energy $E = -g(p, \partial_t)$ and angular momentum $L = g(p, \partial_\phi)$ along geodesics of a metric with these Killing fields; the reduction of equatorial Kerr geodesics to one radial equation $\dot r^2 = R(r; E, L)$; circular orbits as double roots of $R$, radial stability as $R'' < 0$ there and marginal stability as $R'' = 0$; then the explicit formulas above. Checks: at $\chi = 0$, $Z_1 = Z_2 = 3$ and both signs give $6M$; at $\chi = 1$, $Z_1 = 1$ and $Z_2 = 2$, giving $M(5 \mp 4)$. The extremal values are limits only: as $\chi \to 1^-$ the prograde $r_{\mathrm{ms}}$ and $r_+$ both tend to $M$ in Boyer–Lindquist coordinates while the proper radial distance between them diverges, so the orbit does not approach the horizon physically. Using $r_{\mathrm{ms}}$ as the inner edge of a thin accretion disk, and the resulting radiative efficiency, is an astrophysical model assumption, not part of the theorem.

## Sources

- J. M. Bardeen, W. H. Press and S. A. Teukolsky, "Rotating black holes: locally nonrotating frames, energy extraction, and scalar synchrotron radiation", The Astrophysical Journal 178 (1972), 347–369. https://doi.org/10.1086/151796
- S. A. Teukolsky, "The Kerr metric", Classical and Quantum Gravity 32 (2015), 124006; arXiv:1410.2130v2. https://doi.org/10.1088/0264-9381/32/12/124006
