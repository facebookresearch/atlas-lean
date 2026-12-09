# Filament-angle bistability of a planar lamellipodium

In the rigid-filament, planar reduction of the Filament Based Lamellipodium Model, two families of straight actin filaments make angles $\omega$ and $\pi - \omega$ with the leading edge, with $\omega \in [0, \pi/2]$. Their crossing angle is $\varphi = \pi - 2\omega$. The membrane force $f_{mem}$ and stress-fibre force $f_{stress}$ act normal to the edge. The angle then obeys an autonomous ODE whose right-hand side is $m(\omega)$ times

$$
\cos\omega \left( \frac{f_{stress} - f_{mem}}{4} + h(\omega) \right),
\qquad
h(\omega) = \mu_T (\pi - 2\omega - \varphi_0) - 2\omega\, \bar\mu_{TM} (\pi - 2\omega - \bar\varphi)_+ .
$$

Here $m$ is any function that is continuous and positive on $[0, \pi/2]$, and $\mu_T > 0$ is the cross-link twisting stiffness with equilibrium angle $\varphi_0$. Myosin acts only on sufficiently antiparallel crossings, with twisting stiffness $\mu_{TM}(\varphi) = \bar\mu_{TM} (\varphi - \bar\varphi)_+$, where $0 < \varphi_0 < \bar\varphi < \pi$.

**Lemma 1.** If

$$
\frac{\bar\mu_{TM}}{\mu_T} > \frac{\bar\varphi + \pi - 2\varphi_0 + 2\sqrt{(\pi - \varphi_0)(\bar\varphi - \varphi_0)}}{(\pi - \bar\varphi)^2},
$$

then $h$ has exactly three simple zeros on $(0, \pi/2)$:

$$
\frac{\pi}{2} > \omega_{10} = \frac{\pi - \varphi_0}{2} > \frac{\pi - \bar\varphi}{2} > \omega_{20} > \omega_{30} > 0 .
$$

**Theorem 2.** Under this condition, and for $|f_{stress} - f_{mem}|$ small enough, the angle equation has four stationary solutions:

$$
\omega_0 = \frac{\pi}{2} > \omega_1 = \frac{\pi - \varphi_0}{2} + \frac{f_{stress} - f_{mem}}{8\mu_T} > \frac{\pi - \bar\varphi}{2} > \omega_2 > \omega_3 > 0 .
$$

Of these, $\omega_1$ (cross-link dominated) and $\omega_3$ (collapsed by myosin) are asymptotically stable, while $\omega_0$ and $\omega_2$ are unstable. From every initial angle in $[0, \pi/2]$ the angle equation has a forward solution that stays in $[0, \pi/2]$. At a stable state the edge protrudes at the constant speed $\dot y = v \sin\omega_{1,3} - (f_{stress} + f_{mem})/(\mu_A L)$, where $\mu_A > 0$ and $L > 0$.

## Sources

- Hirsch S, Manhart A, Schmeiser C. Mathematical modeling of myosin induced bistability of lamellipodial fragments. *Journal of Mathematical Biology* 74 (2017) 1–22. <https://doi.org/10.1007/s00285-016-1008-2>. PMCID: PMC5206284.
