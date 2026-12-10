# Existence and uniqueness of the GBA steady state

Without forest, a mean-field forest-grass-fire model reduces to a grassland subsystem of grass, burning and ash. This page asks how many steady states this subsystem has with grass, fire and ash all present, and where their grass fraction lies.

**Setting.** Land cover fractions of grass $G$, burning $B$ and ash $A$, with $G+B+A=1$, follow the forest-free ($F=0$) restriction of the nonspatial mean-field limit of a spatial stochastic forest-fire (FGBA) model. When we eliminate $A=1-G-B$, this restriction is

$$\dot G=\gamma(1-G-B)-\Phi_G(G)G-\beta_GBG,\qquad \dot B=\Phi_G(G)G+\beta_GGB-qB.$$

Here $\beta_G$ is the fire-spread rate in grass, $q$ is the fire quenching rate, and $\gamma$ is the ash-to-grass recovery rate. $\Phi_G\ge0$ is a smooth nondecreasing sigmoidal flammability function of grass cover (spontaneous ignitions). All rates are positive. Grass flammability is strictly positive, $\Phi_G>0$ on $(0,1]$, as for the source's sigmoids with a positive baseline ignition rate $g_0$. Without it, the fire-free all-grass state $G=1$, $B=A=0$ is a further steady state on $F=0$. The simplex $\{G,B\ge0,\ G+B\le1\}$ is forward invariant. A grass-burning-ash (GBA) steady state is a steady state $(\bar G,\bar B,\bar A)$ of this subsystem, with $\bar A=1-\bar G-\bar B$, in which $\bar G$, $\bar B$ and $\bar A$ are all nonzero. Steady states solve

$$\Phi_G(\bar G)=(1-\bar G)\frac{\gamma q}{\gamma+q}\Big(\frac1{\bar G}-\frac{\beta_G}{q}\Big).$$

**Proposition.** If $\Phi_G>0$ on $(0,1]$, then for all positive $\gamma,q,\beta_G$ there is a unique grass-burning-ash (GBA) steady state, and $\bar G<q/\beta_G$.

## Expansion

The right side of the steady-state equation is strictly decreasing in $\bar G$ on $(0,q/\beta_G)$. It blows up at $0$ and vanishes at $q/\beta_G$ or $1$. But $\Phi_G$ is nondecreasing and strictly positive there, so the two curves cross exactly once, strictly before the right side vanishes.

## Sources

- Kimberly Shen, Simon Levin, Denis D. Patterson, "Spatial modeling of forest-savanna bistability: Impacts of fire dynamics and timescale separation", *Journal of Mathematical Biology* 92(3) (2026), 44, proposition on existence and uniqueness of the GBA steady state (Section 3.1) and its proof in Appendix A, <https://doi.org/10.1007/s00285-026-02363-9> (preprint arXiv:2505.01149).
