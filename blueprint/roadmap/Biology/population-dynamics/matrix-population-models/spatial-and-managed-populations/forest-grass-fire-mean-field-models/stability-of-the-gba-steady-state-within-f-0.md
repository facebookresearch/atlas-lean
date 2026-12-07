# Stability of the GBA steady state within F = 0

Without forest, a mean-field forest-grass-fire model reduces to a two-variable grassland subsystem of grass and burning, with ash as the remainder. This page asks whether the steady state of that subsystem, with grass, fire and ash all present, is stable to small perturbations that keep forest absent.

**Setting.** Land cover fractions of grass $G$, burning $B$ and ash $A$, with $G+B+A=1$, follow the forest-free ($F=0$) restriction of the nonspatial mean-field limit of a spatial stochastic forest-fire (FGBA) model. When we eliminate $A=1-G-B$, this restriction is

$$\dot G=\gamma(1-G-B)-\Phi_G(G)G-\beta_GBG,\qquad \dot B=\Phi_G(G)G+\beta_GGB-qB.$$

Here $\beta_G$ is the fire-spread rate in grass, $q$ is the fire quenching rate, and $\gamma$ is the ash-to-grass recovery rate. $\Phi_G\ge0$ is a smooth nondecreasing sigmoidal flammability function of grass cover (spontaneous ignitions), with $\Phi_G>0$ on $(0,1]$. All rates are positive. The grass-burning-ash (GBA) steady state is the steady state $(\bar G,\bar B,\bar A)$ of this subsystem, with $\bar A=1-\bar G-\bar B$, in which $\bar G$, $\bar B$ and $\bar A$ are all nonzero. It is unique and satisfies $\bar G<q/\beta_G$ ([Existence and uniqueness of the GBA steady state](existence-and-uniqueness-of-the-gba-steady-state.md)). It solves

$$\Phi_G(\bar G)=(1-\bar G)\frac{\gamma q}{\gamma+q}\Big(\frac1{\bar G}-\frac{\beta_G}{q}\Big).$$

Linear stability within $\{F=0\}$ means that all eigenvalues of the $2\times2$ Jacobian of this subsystem at $(\bar G,\bar B)$ have strictly negative real parts.

**Theorem.** The GBA steady state is linearly stable to perturbations within $\{F=0\}$ for all parameter values.

## Expansion

The $2\times2$ Jacobian on $F=0$ has negative trace, because $\bar G<q/\beta_G$. It has positive determinant, because the slope of $\Phi_G$ exceeds the negative slope of the right side of the steady-state equation. So Routh-Hurwitz gives stability.

## Sources

- Kimberly Shen, Simon Levin, Denis D. Patterson, "Spatial modeling of forest-savanna bistability: Impacts of fire dynamics and timescale separation", *Journal of Mathematical Biology* 92(3) (2026), 44, Theorem 1 (Section 3.1.1), <https://doi.org/10.1007/s00285-026-02363-9> (preprint arXiv:2505.01149).
