# Stripe versus hexagon selection and bistability window

In the hexagonal-lattice amplitude equations with $g_2 > g_1 > 0$ and quadratic resonance $\gamma > 0$, hexagonal spots bifurcate subcritically down to $\mu_H < 0$ and remain linearly stable up to $\mu_R$, whereas stripes bifurcate supercritically for $\mu > 0$ and gain stability at $\mu_S < \mu_R$, producing an explicit hexagon–stripe bistability window $(\mu_S, \mu_R)$.

**Setting.** Consider the hexagonal-lattice resonant-triad amplitude equations with $g_2 > g_1 > 0$, $\gamma > 0$ (the case $\gamma < 0$ is conjugate under $A_j \mapsto -A_j$), and unfolding parameter $\mu \in \mathbb{R}$. Define the three exact bifurcation thresholds

$$\mu_H = -\frac{\gamma^2}{4(g_1 + 2 g_2)} < 0, \qquad \mu_S = \frac{\gamma^2 g_1}{(g_2 - g_1)^2} > 0, \qquad \mu_R = \frac{\gamma^2 (2 g_1 + g_2)}{(g_2 - g_1)^2} > \mu_S.$$

**Theorem (Hexagon–stripe stability exchange and bistability).** Within the six-dimensional hexagonal-lattice amplitude space (modulo the two neutral translation phase modes satisfying $\delta\phi_1 + \delta\phi_2 + \delta\phi_3 = 0$):

1. **Stripes (rolls):** For $\mu > 0$, the stripe branch $A_1 = \sqrt{\mu / g_1}$, $A_2 = A_3 = 0$ exists and is orbitally linearly stable if and only if $\mu > \mu_S$.

2. **Hexagons (spots):** The $H_+$ hexagonal branch $A_1 = A_2 = A_3 = R_+(\mu) > 0$, where

$$R_+(\mu) = \frac{\gamma + \sqrt{\gamma^2 + 4\mu(g_1 + 2 g_2)}}{2(g_1 + 2 g_2)},$$

exists for all $\mu \ge \mu_H$ (turning around at a saddle-node bifurcation at $\mu = \mu_H < 0$) and is orbitally linearly stable on the exact interval $\mu_H < \mu < \mu_R$, where its symmetric amplitude eigenvalue, phase-locking eigenvalue $-3\gamma R_+$, and twofold asymmetric eigenvalue $2 R_+ ((g_2 - g_1) R_+ - \gamma)$ are all strictly negative.

3. **Bistability:** Comparing the stripe and $H_+$ hexagon branches, both are simultaneously linearly stable on the open overlap window $\mu \in (\mu_S, \mu_R)$; for $\mu_H < \mu < \mu_S$ only $H_+$ hexagons are stable, and for $\mu > \mu_R$ only stripes are stable.

## Depends on

- [Hexagonal-lattice resonant-triad amplitude equations](hexagonal-lattice-resonant-triad-amplitude-equations.md)

## Proof depends on

- [Hexagonal-lattice resonant-triad amplitude equations](hexagonal-lattice-resonant-triad-amplitude-equations.md)

## Sources

- F. H. Busse, "The stability of finite amplitude cellular convection and its relation to an extremum principle", *Journal of Fluid Mechanics* 30(4) (1967), 625–649, Sec. 4. <https://doi.org/10.1017/s0022112067001661>
- R. Hoyle, *Pattern Formation: An Introduction to Methods*, Cambridge University Press (2006), Ch. 5, §5.5 (hexagons and rolls on a hexagonal lattice). <https://doi.org/10.1017/cbo9780511616051>
- M. C. Cross and P. C. Hohenberg, "Pattern formation outside of equilibrium", *Reviews of Modern Physics* 65(3) (1993), 851–1112, Sec. IV.A. <https://doi.org/10.1103/RevModPhys.65.851>
