# No bistability in the fire-free tree–grass model

This page treats a tree–grass model in the absence of fire. It asks whether two different vegetation states among grassland, forest and savanna can be stable for the same parameters.

**Model.** Let $G$ and $T$ be grass and tree biomass under mean annual rainfall $\mathbf W$ and targeted fire frequency $f\ge0$:

$$
\begin{aligned}
\frac{dG}{dt}&=g_G(\mathbf W)\,G\Big(1-\frac{G}{K_G(\mathbf W)}\Big)-\delta_GG-\eta_{TG}(\mathbf W)\,TG-\lambda_{fG}(\mathbf W)\,fG,\\
\frac{dT}{dt}&=g_T(\mathbf W)\,T\Big(1-\frac{T}{K_T(\mathbf W)}\Big)-\delta_TT-f\,\vartheta(T)\,\omega(G)\,T,
\end{aligned}
$$

with $g_X(\mathbf W)=\gamma_X\mathbf W/(b_X+\mathbf W)$ ($X=G,T$), fire intensity $\omega(G)=G^2/(G^2+\alpha^2)$ and tree fire sensitivity $\vartheta(T)=\lambda_{fT}^{\min}+(\lambda_{fT}^{\max}-\lambda_{fT}^{\min})e^{-pT}$. Here $g_X(\mathbf W)$ is the growth rate of biomass $X$ at rainfall $\mathbf W$, with maximal rate $\gamma_X$ and half-saturation rainfall $b_X$. $K_G(\mathbf W)$ and $K_T(\mathbf W)$ are the carrying capacities of grass and tree biomass, and $\delta_G$ and $\delta_T$ are the rates of grass and tree biomass loss to herbivory (grazing, browsing) or human action. $\lambda_{fG}(\mathbf W)$ is the fire-induced grass mortality, and $\eta_{TG}(\mathbf W)$ is the effect of tree biomass on grass biomass. $\alpha$ is the grass biomass at which fire intensity is half its maximum. $\lambda_{fT}^{\max}$ is the maximal portion of tree biomass lost to fire in open vegetation, and $\lambda_{fT}^{\min}$ is the minimal portion lost when tree biomass is very large. $p$ is the rate at which tree fire sensitivity decays with tree biomass.

The *grassland equilibrium* is $\mathbf E_G=(G^*,0)$ with $G^*=K_G(\mathbf W)\big(1-(\delta_G+\lambda_{fG}(\mathbf W)f)/g_G(\mathbf W)\big)>0$. The *forest equilibrium* is $\mathbf E_F=(0,T^*)$ with $T^*=K_T(\mathbf W)\big(1-\delta_T/g_T(\mathbf W)\big)>0$. A *savanna equilibrium* $\mathbf E_S=(G_*,T_*)$ with $G_*,T_*>0$ solves $g_G(1-G_*/K_G)=\delta_G+\lambda_{fG}f+\eta_{TG}T_*$ and $g_T(1-T_*/K_T)=\delta_T+f\vartheta(T_*)\omega(G_*)$. *Bistability* of two of these kinds means that an equilibrium of each kind exists and both are locally asymptotically stable for the same parameters. An equilibrium is locally asymptotically stable when nearby solutions stay near it and converge to it.

**Proposition.** If $f=0$, grassland–forest, grassland–savanna and forest–savanna bistability cannot occur.

## Expansion

With $f=0$ the tree equation decouples, and the system becomes of Lotka–Volterra type. It is competitive only when $\eta_{TG}\ge0$; for $\eta_{TG}<0$ it is no longer competitive.

## Depends on

- [Threshold stability of desert, grassland and forest equilibria in a tree–grass fire model](threshold-stability-of-desert-grassland-and-forest-equilibria.md)
- [At most one savanna equilibrium without fire](at-most-one-savanna-equilibrium-without-fire.md)

## Proof depends on

None.

## Sources

- Ivric Valaire Yatat Djeumen, Yves Dumont, Anna Doizy, P. Couteron, "On the usefulness of a minimalistic model to study tree-grass biomass distributions along biogeographic gradients in the savanna biome", arXiv:2005.05654: Appendix A, Remark 3(iii). <https://doi.org/10.48550/arXiv.2005.05654>
- Published version: I. V. Yatat Djeumen, Y. Dumont, A. Doizy, P. Couteron, "A minimalistic model of vegetation physiognomies in the savanna biome", Ecological Modelling 440 (2021), 109381, <https://doi.org/10.1016/j.ecolmodel.2020.109381>.
