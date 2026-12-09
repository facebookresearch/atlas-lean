# Holt–Pulliam source–sink persistence threshold and equilibrium

In the continuous-time Holt–Pulliam two-patch source–sink dispersal model coupling a logistic source patch to a demographic sink with mortality $s_2 > 0$, the metapopulation persists at a unique positive equilibrium iff source growth exceeds effective emigration loss $r_1 > d_{12} s_2 / (s_2 + d_{21})$, sustaining permanent sink occupancy.

**Setting.** Consider two patches with densities $(N_1, N_2) \in [0, \infty)^2$ governed by Holt's continuous-time source–sink ODE system (the continuous-time analogue of Pulliam's source–sink regulation model)

$$\dot{N}_1 = r_1\, N_1 \left(1 - \frac{N_1}{K_1}\right) - d_{12}\, N_1 + d_{21}\, N_2, \qquad \dot{N}_2 = -s_2\, N_2 + d_{12}\, N_1 - d_{21}\, N_2,$$

with source intrinsic growth rate $r_1 > 0$, source carrying capacity $K_1 > 0$, sink net per-capita mortality $s_2 > 0$, emigration rate $d_{12} > 0$ from source to sink, and return dispersal rate $d_{21} \ge 0$ from sink to source.

**Theorem (Source–sink persistence threshold).** Define the critical source-loss rate $\theta = d_{12} s_2 / (s_2 + d_{21}) > 0$.

1. **Extinction regime ($r_1 \le \theta$):** The origin $(0, 0)$ is the unique nonnegative equilibrium and globally attracts every trajectory in $[0, \infty)^2$: excessive emigration into the sink drives both patches to extinction.

2. **Source–sink persistence regime ($r_1 > \theta$):** There exists a unique strictly positive equilibrium $(N_1^*, N_2^*) \in \mathbb{R}_{>0}^2$, given explicitly by

$$N_1^* = K_1 \left(1 - \frac{d_{12}\, s_2}{r_1 (s_2 + d_{21})}\right) > 0, \qquad N_2^* = \frac{d_{12}}{s_2 + d_{21}}\, N_1^* > 0.$$

When $d_{21} > 0$, $(N_1^*, N_2^*)$ is globally asymptotically stable on $[0, \infty)^2 \setminus \{(0, 0)\}$; when $d_{21} = 0$, it attracts every trajectory with $N_1(0) > 0$ (while trajectories on the invariant axis $N_1 = 0$ decay exponentially to $(0, 0)$). Thus immigration maintains a permanent sink subpopulation $N_2^* > 0$ despite negative local growth $-s_2 < 0$, and total abundance $N_1^* + N_2^*$ can exceed $K_1$ when $d_{12} > 0$ and $s_2$ is small relative to $r_1$.

## Expansion

Statement prerequisites:

- [Levins metapopulation model](../../levins-metapopulation-model/levins.md)

Proof prerequisites:

- [Levins metapopulation model](../../levins-metapopulation-model/levins.md)

## Sources

- R. D. Holt, "Population dynamics in two-patch environments: Some anomalous consequences of an optimal habitat distribution", *Theoretical Population Biology* 28(2) (1985), 181–208, Sec. 2 (continuous-time two-patch source–sink model). <https://doi.org/10.1016/0040-5809(85)90027-9>
- H. R. Pulliam, "Sources, Sinks, and Population Regulation", *The American Naturalist* 132(5) (1988), 652–661, Sec. "A Simple Model" (discrete-time source–sink framework). <https://doi.org/10.1086/284880>
