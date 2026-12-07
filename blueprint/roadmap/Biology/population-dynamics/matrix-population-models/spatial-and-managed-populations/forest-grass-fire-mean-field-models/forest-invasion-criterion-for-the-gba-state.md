# Forest invasion criterion for the GBA state

In a mean-field forest-grass-fire model, a grassland can hold a steady state with no forest and with grass, fire and ash all present. This page asks when a small amount of forest added to that grassland dies out, and when it grows.

**Model.** Land cover fractions of forest $F$, grass $G$, burning $B$ and ash $A$, with $F+G+B+A=1$, follow the nonspatial mean-field limit of a spatial stochastic forest-fire (FGBA) model:

$$\begin{aligned}
\dot F&=(\varphi_GG+\varphi_AA)F-\beta_FBF-\Phi_F(G)F-\mu F,\\
\dot G&=\gamma A+\mu F-\varphi_GFG-\Phi_G(G)G-\beta_GBG,\\
\dot B&=\Phi_G(G)G+\Phi_F(G)F+(\beta_GG+\beta_FF)B-qB,\\
\dot A&=qB-\gamma A-\varphi_AFA.
\end{aligned}$$

Here $\varphi_G$ and $\varphi_A$ are the forest seeding rates into grass and into ash. $\mu$ is non-fire forest mortality (forest reverting to grass). $\beta_G$ and $\beta_F$ are the fire-spread rates in grass and in forest. $q$ is the fire quenching rate and $\gamma$ is the ash-to-grass recovery rate. $\Phi_G,\Phi_F\ge0$ are smooth nondecreasing sigmoidal flammability functions of grass cover (spontaneous ignitions). Grass flammability is strictly positive, $\Phi_G>0$ on $(0,1]$. All rates are positive.

The grass-burning-ash (GBA) steady state is the steady state $(0,\bar G,\bar B,\bar A)$ of this system with no forest, $\bar A=1-\bar G-\bar B$, in which $\bar G$, $\bar B$ and $\bar A$ are all nonzero. On $F=0$, its grass fraction solves

$$\Phi_G(\bar G)=(1-\bar G)\frac{\gamma q}{\gamma+q}\Big(\frac1{\bar G}-\frac{\beta_G}{q}\Big).$$

**Proposition.** The GBA steady state is stable to invasion by forest exactly when

$$\beta_F\bar B+\Phi_F(\bar G)+\mu>\varphi_G\bar G+\varphi_A\bar A .$$

## Expansion

On the full system, the Jacobian at $F=0$ is block lower triangular. The forest direction has an eigenvalue equal to the per capita forest growth rate $\varphi_G\bar G+\varphi_A\bar A-\beta_F\bar B-\Phi_F(\bar G)-\mu$. Forest is excluded when fire-driven and natural tree mortality outweigh seeding into grass and ash. When the inequality reverses, forest invades. Coexistence of a stable grassland with a stable forest state (bistability) arises from the sigmoidal flammability.

## Sources

- Kimberly Shen, Simon Levin, Denis D. Patterson, "Spatial modeling of forest-savanna bistability: Impacts of fire dynamics and timescale separation", *Journal of Mathematical Biology* 92(3) (2026), 44, second stability result of Section 3.1.1 (stability of the GBA steady state to forest invasion) and its proof, <https://doi.org/10.1007/s00285-026-02363-9> (preprint arXiv:2505.01149).
