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

This node is to be broken down. A good expansion adds pages for: conserved energy $E = -g(p, \partial_t)$ and angular momentum $L = g(p, \partial_\phi)$ along geodesics of a metric with these Killing fields; the reduction of equatorial Kerr geodesics to one radial equation $\dot r^2 = R(r; E, L)$; circular orbits as double roots of $R$, radial stability as $R'' < 0$ there and marginal stability as $R'' = 0$; then the explicit formulas above. Checks: at $\chi = 0$, $Z_1 = Z_2 = 3$ and both signs give $6M$; at $\chi = 1$, $Z_1 = 1$ and $Z_2 = 2$, giving $M(5 \mp 4)$. The extremal values are limits only: as $\chi \to 1^-$ the prograde $r_{\mathrm{ms}}$ and $r_+$ both tend to $M$ in Boyer–Lindquist coordinates while the proper radial distance between them diverges, so the orbit does not approach the horizon physically. Locators in Bardeen, Press and Teukolsky (1972), §II: part 1 is their Eq. (2.16); part 2 is Eqs. (2.12), (2.17) and (2.18), where the root of (2.17) is identified as the circular photon orbit, the innermost boundary of the circular orbits; part 3 is Eqs. (2.20) and (2.21), and the value of $\tilde E$ at $r_{\mathrm{ms}}$ is the first of the three equivalent conditions (2.20), $1 - \tilde E^2 \ge \tfrac23 M/r$, taken with equality; part 4 is the sentence after (2.21) and the first line of Eq. (2.23), $\tilde E \to 3^{-1/2}$ at $r_{\mathrm{ms}}$ as $a \to M$; the statement that the proper radial distance from $r_{\mathrm{ms}}$ to the horizon diverges as $a \to M$ is the discussion of their Fig. 2 on p. 352 (distance from $r_{\mathrm{mb}}$ to $r_{\mathrm{ms}}$ infinite, from $r_+$ to $r_{\mathrm{mb}}$ finite). Favata's §III restates $r_{\mathrm{ms}}$ and $\tilde E$ in the same notation. Using $r_{\mathrm{ms}}$ as the inner edge of a thin accretion disk, and the resulting radiative efficiency, is an astrophysical model assumption, not part of the theorem.

## Sources

- J. M. Bardeen, W. H. Press and S. A. Teukolsky, "Rotating black holes: locally nonrotating frames, energy extraction, and scalar synchrotron radiation", The Astrophysical Journal 178 (1972), 347–369, §II, pp. 350–353, Eqs. (2.12), (2.16)–(2.18), (2.20)–(2.21) and (2.23), Figs. 1–2. https://doi.org/10.1086/151796 (scan: [NASA ADS](https://articles.adsabs.harvard.edu/pdf/1972ApJ...178..347B))
- M. Favata, "Conservative corrections to the innermost stable circular orbit (ISCO) of a Kerr black hole", Physical Review D 83 (2011), 024028; arXiv:1010.2553v2, §III, Eqs. (3.2)–(3.4) ($r_{\mathrm{ms}}$, $\tilde E$ and the marginal-stability condition). https://doi.org/10.1103/PhysRevD.83.024028
- S. A. Teukolsky, "The Kerr metric", Classical and Quantum Gravity 32 (2015), 124006; arXiv:1410.2130v2. https://doi.org/10.1088/0264-9381/32/12/124006
