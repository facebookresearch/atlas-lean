# Zero steady current at thermal equilibrium

In an overdamped periodic potential at uniform temperature with zero external force ($F = 0$), the unique periodic stationary probability density is the equilibrium Boltzmann distribution and its steady probability current vanishes identically, regardless of any spatial asymmetry of the potential.

**Setting.** Consider the overdamped Smoluchowski equation with period $L > 0$, friction $\gamma > 0$, temperature $T > 0$, Einstein diffusivity $D = k_B T / \gamma$, smooth $L$-periodic potential $U \in C^2(\mathbb{R})$, and zero external load $F = 0$.

**Theorem (Equilibrium no-ratchet theorem).** Let $P \in C^1(\mathbb{R})$ be an $L$-periodic normalized stationary solution ($P(x+L) = P(x)$, $\int_0^L P(x)\,dx = 1$, constant current $J$). Then:

1. The steady current is identically zero: $J = 0$.
2. $P$ is uniquely given by the periodic **Boltzmann density**

$$P_{\mathrm{eq}}(x) = \frac{e^{-U(x)/(k_B T)}}{Z}, \qquad Z = \int_0^L e^{-U(y)/(k_B T)}\, dy > 0.$$

In particular, broken spatial inversion symmetry of $U$ alone cannot generate directed transport at thermal equilibrium; sustained nonzero current requires either an external force ($F \ne 0$) or a nonequilibrium driving mechanism that violates detailed balance.

## Expansion

Statement prerequisites:

- [Overdamped Smoluchowski equation in a periodic potential](overdamped-smoluchowski-equation-in-periodic-potential.md)

Proof prerequisites:

- [Overdamped Smoluchowski equation in a periodic potential](overdamped-smoluchowski-equation-in-periodic-potential.md)

## Sources

- H. Risken, *The Fokker-Planck Equation: Methods of Solution and Applications*, 2nd ed., Springer (1989; 2nd printing 1996), Ch. 11, §11.2. <https://doi.org/10.1007/978-3-642-61544-3>
- F. Jülicher, A. Ajdari, and J. Prost, "Modeling molecular motors", *Reviews of Modern Physics* 69(4) (1997), 1269–1282, Sec. II. <https://doi.org/10.1103/RevModPhys.69.1269>
- P. Reimann, "Brownian motors: noisy transport far from equilibrium", *Physics Reports* 361(2–4) (2002), 57–265, Sec. 2.4, Eqs. (2.31)–(2.33). <https://doi.org/10.1016/S0370-1573(01)00081-3>
