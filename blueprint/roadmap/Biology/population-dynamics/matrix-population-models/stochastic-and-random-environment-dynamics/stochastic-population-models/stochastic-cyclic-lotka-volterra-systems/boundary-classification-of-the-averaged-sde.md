# Boundary classification of the averaged SDE

This page concerns the one-dimensional diffusion obtained by averaging the stochastic cyclic Lotka–Volterra (rock–paper–scissors) particle system over its fast periodic orbits. It asks which kind of boundary point, in Feller's classification, each end of its state interval is: the centre and the boundary of the simplex.

**Fast loops.** On the simplex $S = \{x = (x_0, x_1, x_2) \in [0,1]^3 : \sum_i x_i = 1\}$ (indices modulo 3), the cyclic Lotka–Volterra flow $\dot x_i = x_i(x_{i-1} - x_{i+1})$ conserves $z(x) = x_0x_1x_2 \in (0, \tfrac1{27})$: the simplex interior is foliated by periodic orbits of period $T(z)$, with $T(z) \to 2\pi\sqrt{3}$ as $z \to \tfrac1{27}$ and $T(z) \sim -3\ln z$ as $z \to 0$. The value $z = \tfrac1{27}$ is taken only at the centre $(\tfrac13, \tfrac13, \tfrac13)$, and $z = 0$ exactly on the boundary of the simplex. For a function $g$ on the loop $\{z(x) = z\}$, $\langle g\rangle_z = \frac1{T(z)}\int_0^{T(z)} g(x(t))\,dt$ is its time average along the periodic orbit $x(t)$ on that loop. Let $m(z) = -\langle x_{i+1}\dot x_i\rangle_z$ (independent of $i$), equivalently $m = -A/T$ with $A(z)$ the signed area of the loop, $A' = T$. The parameter $a \ge 0$ is the spontaneous switching rate of the particle system.

**Averaged SDE.** For $z_0 \in (0, \tfrac1{27})$ and $W$ a standard Brownian motion, consider

$$dZ = 3\big(a\,m(Z) - Z\big)\,dt + \sqrt{6\,Z\,m(Z)}\,dW, \qquad Z(0) = z_0,$$

whose generator is $\mathcal{L}_{\mathrm{avg}}f = 3(am - z)f' + 3zm f''$.

**Feller's classification.** A boundary point of a one-dimensional diffusion is *regular* if the process can reach it from the interior in finite time and can also start from it into the interior. It is *exit* if the process can reach it but cannot leave it. It is *entrance* if the process cannot reach it from the interior but can start from it.

**Lemma.** In this SDE the boundary $z = \tfrac1{27}$ (the centre) is entrance for all $a \ge 0$, while $z = 0$ (the boundary of the simplex) is entrance for $a \ge 1$, regular for $0 < a < 1$ and exit for $a = 0$.

## Depends on

None.

## Proof depends on

None.

## Remark

Spontaneous switching ($a$) pushes orbits towards the centre, while demographic noise pushes them outwards; $a = 1$ is where the boundary stops being reachable.

## Sources

- Julien Barré, Bastien Fernandez and Grégoire Panel, "Slow-fast dynamics in stochastic Lotka–Volterra systems", *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 61 (2025), 1878–1896, <https://doi.org/10.1214/24-aihp1467>. Preprint version: arXiv:2205.04370 (2022), Section 2 (lemma classifying the boundary points of the averaged SDE), <https://doi.org/10.48550/arXiv.2205.04370>.
