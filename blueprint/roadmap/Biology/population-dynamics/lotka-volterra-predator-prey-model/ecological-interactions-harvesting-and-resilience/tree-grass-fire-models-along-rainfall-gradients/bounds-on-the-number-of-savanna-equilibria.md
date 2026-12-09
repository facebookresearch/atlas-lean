# Bounds on the number of savanna equilibria

This page counts the savanna equilibria (states where grass and trees coexist) of a two-variable tree–grass model with fire. It asks how their possible number depends on whether trees compete with grass, facilitate it, or do not affect it.

**Model.** Let $G$ and $T$ be grass and tree biomass under mean annual rainfall $\mathbf W$ and targeted fire frequency $f\ge0$:

$$
\begin{aligned}
\frac{dG}{dt}&=g_G(\mathbf W)\,G\Big(1-\frac{G}{K_G(\mathbf W)}\Big)-\delta_GG-\eta_{TG}(\mathbf W)\,TG-\lambda_{fG}(\mathbf W)\,fG,\\
\frac{dT}{dt}&=g_T(\mathbf W)\,T\Big(1-\frac{T}{K_T(\mathbf W)}\Big)-\delta_TT-f\,\vartheta(T)\,\omega(G)\,T,
\end{aligned}
$$

with $g_X(\mathbf W)=\gamma_X\mathbf W/(b_X+\mathbf W)$ ($X=G,T$), fire intensity $\omega(G)=G^2/(G^2+\alpha^2)$ and tree fire sensitivity $\vartheta(T)=\lambda_{fT}^{\min}+(\lambda_{fT}^{\max}-\lambda_{fT}^{\min})e^{-pT}$. Here $g_X(\mathbf W)$ is the growth rate of biomass $X$ at rainfall $\mathbf W$, with maximal rate $\gamma_X$ and half-saturation rainfall $b_X$. $K_G(\mathbf W)$ and $K_T(\mathbf W)$ are the carrying capacities of grass and tree biomass, and $\delta_G$ and $\delta_T$ are the rates of grass and tree biomass loss to herbivory (grazing, browsing) or human action. $\lambda_{fG}(\mathbf W)$ is the fire-induced grass mortality, and $\eta_{TG}(\mathbf W)$ is the effect of tree biomass on grass biomass. $\alpha$ is the grass biomass at which fire intensity is half its maximum. $\lambda_{fT}^{\max}$ is the maximal portion of tree biomass lost to fire in open vegetation, and $\lambda_{fT}^{\min}$ is the minimal portion lost when tree biomass is very large. $p$ is the rate at which tree fire sensitivity decays with tree biomass. The sign of $\eta_{TG}$ distinguishes tree-on-grass competition ($\eta_{TG}>0$), facilitation ($\eta_{TG}<0$) and neutrality ($\eta_{TG}=0$).

A *savanna equilibrium* $\mathbf E_S=(G_*,T_*)$ with $G_*,T_*>0$ solves $g_G(1-G_*/K_G)=\delta_G+\lambda_{fG}f+\eta_{TG}T_*$ and $g_T(1-T_*/K_T)=\delta_T+f\vartheta(T_*)\omega(G_*)$.

**Proposition.** Under competition ($\eta_{TG}>0$) the system has between zero and four savanna equilibria; under facilitation ($\eta_{TG}<0$) between zero and five; in the neutral case ($\eta_{TG}=0$) between zero and two.

## Expansion

Eliminating $G_*$ through the grass isocline (a line in $(G,T)$) and substituting the result into the tree isocline gives a scalar equation. In that equation the sigmoid $\omega$ and the exponential $\vartheta$ create several sign changes, which yields the bound on the number of roots. The extra root under facilitation comes from the grass isocline having positive slope in that case.

## Depends on

None.

## Proof depends on

None.

## Sources

- Ivric Valaire Yatat Djeumen, Yves Dumont, Anna Doizy, P. Couteron, "On the usefulness of a minimalistic model to study tree-grass biomass distributions along biogeographic gradients in the savanna biome", arXiv:2005.05654: Section 3, Proposition 1. <https://doi.org/10.48550/arXiv.2005.05654>
- Published version: I. V. Yatat Djeumen, Y. Dumont, A. Doizy, P. Couteron, "A minimalistic model of vegetation physiognomies in the savanna biome", Ecological Modelling 440 (2021), 109381, <https://doi.org/10.1016/j.ecolmodel.2020.109381>.
