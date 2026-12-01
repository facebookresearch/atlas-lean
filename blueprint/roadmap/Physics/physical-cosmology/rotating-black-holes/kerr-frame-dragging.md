# Frame dragging around a Kerr black hole

**Theorem.** Outside a Kerr black hole an observer at fixed $(r, \theta)$ rotating with angular velocity $\Omega = d\phi/dt$ is timelike exactly when $|\Omega - \omega| < \sqrt\Delta \sin\theta / g_{\phi\phi}$, where $\omega = 2Mar/((r^2 + a^2)^2 - a^2\Delta\sin^2\theta)$ is the frame-dragging rate. Then in the ergoregion every such observer co-rotates, and at the horizon all rates tend to $\Omega_H = a/(r_+^2 + a^2)$.

Setting: the Kerr metric of [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md) with $|a| \le M$, the exterior $r > r_+$ of [horizons and extremality](kerr-horizons-and-extremality.md), and $\theta \in (0, \pi)$. A circular observer has world line tangent to $\partial_t + \Omega\, \partial_\phi$ with $\Omega$ constant.

1. $g_{\phi\phi} > 0$ and $g(\partial_t + \Omega\partial_\phi, \partial_t + \Omega\partial_\phi) = g_{\phi\phi}(\Omega - \omega)^2 - \Delta\sin^2\theta / g_{\phi\phi}$ with $\omega = -g_{t\phi}/g_{\phi\phi}$. So the observer is timelike iff $\Omega_- < \Omega < \Omega_+$, $\Omega_\pm = \omega \pm \sqrt\Delta \sin\theta / g_{\phi\phi}$.
2. $\omega$ has the sign of $a$, and it is the angular velocity $d\phi/dt$ of the observers whose four-velocity is normal to the hypersurfaces $t = \text{const}$ (zero angular momentum observers).
3. Static observers ($\Omega = 0$) exist at a point iff $g_{tt} < 0$, that is, strictly beyond the outer ergosurface $r = r_E(\theta)$ of the [ergoregion](kerr-ergoregion.md); on the ergosurface itself $\partial_t$ is null, so no static observer exists there either. Inside the ergoregion, $\Omega_-$ and $\Omega_+$ both have the sign of $a$: every timelike circular observer rotates with the hole.
4. For each fixed $\theta \in (0, \pi)$, $\Omega_\pm \to \Omega_H = a/(r_+^2 + a^2) = a/(2Mr_+)$ as $r \to r_+$; the limit does not depend on $\theta$. In ingoing Kerr coordinates the Killing field $\chi = \partial_t + \Omega_H \partial_\phi$ is null on the horizon $r = r_+$ and normal to it, and its surface gravity, defined by $\nabla_b(\chi^c\chi_c) = -2\kappa\, \chi_b$ on the horizon, is $\kappa = (r_+ - r_-)/(2(r_+^2 + a^2))$; thus $\kappa = 0$ exactly in the extremal case $|a| = M$.

## Depends on

- [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md)
- [Horizons and extremality of the Kerr metric](kerr-horizons-and-extremality.md)
- [Ergosurface and ergoregion of a Kerr black hole](kerr-ergoregion.md)

## Proof depends on

- [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md)
- [Horizons and extremality of the Kerr metric](kerr-horizons-and-extremality.md)
- [Ergosurface and ergoregion of a Kerr black hole](kerr-ergoregion.md)

## Expansion

For $r > 0$, $\Delta \le r^2 + a^2$ gives $(r^2 + a^2)^2 - a^2\Delta\sin^2\theta \ge (r^2 + a^2)\Sigma > 0$, so $g_{\phi\phi} > 0$ off the axis. Completing the square in $\Omega$ and using $g_{t\phi}^2 - g_{tt}g_{\phi\phi} = \Delta\sin^2\theta$ gives part 1. For part 2, the normal $\nabla t$ has components $(g^{tt}, g^{t\phi})$ in the $(t, \phi)$ block and $g^{t\phi}/g^{tt} = -g_{t\phi}/g_{\phi\phi}$. Part 3: $\Omega = 0$ is allowed iff $g_{tt} < 0$, and when $g_{tt} > 0$ the interval $(\Omega_-, \Omega_+)$ contains $\omega$ but not $0$. Part 4: at $\Delta = 0$, $2Mr_+ = r_+^2 + a^2$ gives $\omega = a/(r_+^2 + a^2)$ independent of $\theta$, and the interval shrinks to that point; the surface gravity follows from the same identity in ingoing coordinates. The Hawking temperature $\kappa/2\pi$ (with $\hbar = k_B = 1$) is a semiclassical identification outside this theorem. Frame dragging far from the hole falls off like $\omega \approx 2J/r^3$, the Lense–Thirring rate.

## Sources

- J. M. Bardeen, W. H. Press and S. A. Teukolsky, "Rotating black holes: locally nonrotating frames, energy extraction, and scalar synchrotron radiation", The Astrophysical Journal 178 (1972), 347–369, §II, Eqs. (2.3)–(2.5) ($\omega = 2Mar/A$ with $A = (r^2 + a^2)^2 - a^2\Delta\sin^2\theta$) and the paragraph after Eq. (2.7) (timelike observers inside the static limit are dragged in the direction of rotation). https://doi.org/10.1086/151796 (scan: [NASA ADS](https://articles.adsabs.harvard.edu/pdf/1972ApJ...178..347B))
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984, Chapter 12. https://doi.org/10.7208/chicago/9780226870373.001.0001
- S. A. Teukolsky, "The Kerr metric", Classical and Quantum Gravity 32 (2015), 124006; arXiv:1410.2130v2, §5, Eq. (5.3) ($\kappa = (r_+ - M)/(2Mr_+)$ and $\Omega = a/(2Mr_+)$, equal to the forms in part 4 since $r_+^2 + a^2 = 2Mr_+$ and $r_+ - r_- = 2(r_+ - M)$). https://doi.org/10.1088/0264-9381/32/12/124006
- D. Tong, [*General Relativity*](https://www.damtp.cam.ac.uk/user/tong/gr/gr.pdf), Cambridge Part III lecture notes (2019), §6.3.3: frame dragging in the ergoregion, the identity (6.28), the Killing vector (6.31) and the horizon value $\Omega = a/(r_+^2 + a^2)$ that makes it null on $r = r_+$.
- H. S. Reall, [*Black Holes*](http://www.damtp.cam.ac.uk/user/hsr1000/black_holes_lectures_2024.pdf), Cambridge Part III (2024), §7.3, Eqs. (7.5)–(7.9) (Kerr coordinates, and $\xi = k + \Omega_H m$ normal to the null surface $r = r_+$ with $\Omega_H = a/(r_+^2 + a^2)$), and §7.6.
