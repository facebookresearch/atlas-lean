# No cycles in the fire-free tree–grass model

This page treats a tree–grass model in the absence of fire. It asks, through Dulac's criterion, whether the model can sustain oscillations or other closed chains of trajectories.

**Model.** Let $G$ and $T$ be grass and tree biomass under mean annual rainfall $\mathbf W$ and targeted fire frequency $f\ge0$:

$$
\begin{aligned}
\frac{dG}{dt}&=g_G(\mathbf W)\,G\Big(1-\frac{G}{K_G(\mathbf W)}\Big)-\delta_GG-\eta_{TG}(\mathbf W)\,TG-\lambda_{fG}(\mathbf W)\,fG,\\
\frac{dT}{dt}&=g_T(\mathbf W)\,T\Big(1-\frac{T}{K_T(\mathbf W)}\Big)-\delta_TT-f\,\vartheta(T)\,\omega(G)\,T,
\end{aligned}
$$

with $g_X(\mathbf W)=\gamma_X\mathbf W/(b_X+\mathbf W)$ ($X=G,T$), fire intensity $\omega(G)=G^2/(G^2+\alpha^2)$ and tree fire sensitivity $\vartheta(T)=\lambda_{fT}^{\min}+(\lambda_{fT}^{\max}-\lambda_{fT}^{\min})e^{-pT}$. Here $g_X(\mathbf W)$ is the growth rate of biomass $X$ at rainfall $\mathbf W$, with maximal rate $\gamma_X$ and half-saturation rainfall $b_X$. $K_G(\mathbf W)$ and $K_T(\mathbf W)$ are the carrying capacities of grass and tree biomass, and $\delta_G$ and $\delta_T$ are the rates of grass and tree biomass loss to herbivory (grazing, browsing) or human action. $\lambda_{fG}(\mathbf W)$ is the fire-induced grass mortality, and $\eta_{TG}(\mathbf W)$ is the effect of tree biomass on grass biomass. $\alpha$ is the grass biomass at which fire intensity is half its maximum. $\lambda_{fT}^{\max}$ is the maximal portion of tree biomass lost to fire in open vegetation, and $\lambda_{fT}^{\min}$ is the minimal portion lost when tree biomass is very large. $p$ is the rate at which tree fire sensitivity decays with tree biomass.

A *Dulac function* for the system is a continuously differentiable function $B$ on the open quadrant $\{G>0,\,T>0\}$ such that the divergence of $B\cdot(dG/dt,\,dT/dt)$ has one sign there and does not vanish identically. A *periodic orbit* is a closed, non-constant trajectory. A *homoclinic cycle* is a trajectory that leaves an equilibrium and returns to it, and a *heteroclinic cycle* is a closed chain of trajectories joining equilibria.

**Proposition.** If $f=0$, $B(T,G)=1/(TG)$ is a Dulac function, so there are no periodic orbits, homoclinic or heteroclinic cycles.

## Expansion

With $f=0$ the tree equation decouples, and the system becomes of Lotka–Volterra type. It is competitive only when $\eta_{TG}\ge0$; for $\eta_{TG}<0$ it is no longer competitive. For every sign of $\eta_{TG}$ the divergence of $(\dot G,\dot T)/(TG)$ is negative, so Dulac's criterion excludes cycles.

## Depends on

None.

## Proof depends on

None.

## Sources

- Ivric Valaire Yatat Djeumen, Yves Dumont, Anna Doizy, P. Couteron, "On the usefulness of a minimalistic model to study tree-grass biomass distributions along biogeographic gradients in the savanna biome", arXiv:2005.05654: Appendix A, Remark 3(iv). <https://doi.org/10.48550/arXiv.2005.05654>
- Published version: I. V. Yatat Djeumen, Y. Dumont, A. Doizy, P. Couteron, "A minimalistic model of vegetation physiognomies in the savanna biome", Ecological Modelling 440 (2021), 109381, <https://doi.org/10.1016/j.ecolmodel.2020.109381>.
