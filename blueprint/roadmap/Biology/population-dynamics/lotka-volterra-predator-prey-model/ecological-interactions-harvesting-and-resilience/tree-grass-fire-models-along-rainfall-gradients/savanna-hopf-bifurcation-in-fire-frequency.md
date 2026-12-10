# Savanna Hopf bifurcation in fire frequency

This page concerns how a savanna equilibrium of a tree–grass model with fire can lose stability as fire frequency varies. It also asks what kind of oscillation is born when the trace of the equilibrium's Jacobian changes sign.

**Model.** Let $G$ and $T$ be grass and tree biomass under mean annual rainfall $\mathbf W$ and targeted fire frequency $f\ge0$:

$$
\begin{aligned}
\frac{dG}{dt}&=g_G(\mathbf W)\,G\Big(1-\frac{G}{K_G(\mathbf W)}\Big)-\delta_GG-\eta_{TG}(\mathbf W)\,TG-\lambda_{fG}(\mathbf W)\,fG,\\
\frac{dT}{dt}&=g_T(\mathbf W)\,T\Big(1-\frac{T}{K_T(\mathbf W)}\Big)-\delta_TT-f\,\vartheta(T)\,\omega(G)\,T,
\end{aligned}
$$

with $g_X(\mathbf W)=\gamma_X\mathbf W/(b_X+\mathbf W)$ ($X=G,T$), fire intensity $\omega(G)=G^2/(G^2+\alpha^2)$ and tree fire sensitivity $\vartheta(T)=\lambda_{fT}^{\min}+(\lambda_{fT}^{\max}-\lambda_{fT}^{\min})e^{-pT}$. Here $g_X(\mathbf W)$ is the growth rate of biomass $X$ at rainfall $\mathbf W$, with maximal rate $\gamma_X$ and half-saturation rainfall $b_X$. $K_G(\mathbf W)$ and $K_T(\mathbf W)$ are the carrying capacities of grass and tree biomass, and $\delta_G$ and $\delta_T$ are the rates of grass and tree biomass loss to herbivory (grazing, browsing) or human action. $\lambda_{fG}(\mathbf W)$ is the fire-induced grass mortality, and $\eta_{TG}(\mathbf W)$ is the effect of tree biomass on grass biomass. $\alpha$ is the grass biomass at which fire intensity is half its maximum. $\lambda_{fT}^{\max}$ is the maximal portion of tree biomass lost to fire in open vegetation, and $\lambda_{fT}^{\min}$ is the minimal portion lost when tree biomass is very large. $p$ is the rate at which tree fire sensitivity decays with tree biomass.

A *savanna equilibrium* $\mathbf E_S=(G_*,T_*)$ with $G_*,T_*>0$ solves $g_G(1-G_*/K_G)=\delta_G+\lambda_{fG}f+\eta_{TG}T_*$ and $g_T(1-T_*/K_T)=\delta_T+f\vartheta(T_*)\omega(G_*)$. The point $\mathbf E_S$ is followed as $f$ varies.

**Jacobian and crossing.** Write $(F_1,F_2)$ for the right-hand sides of the system. Let $J_*(f)$ be their Jacobian matrix with respect to $(G,T)$ at $\mathbf E_S$. The trace *crosses zero transversally* at $f=f_h$ when $\operatorname{tr}J_*(f_h)=0$ and $\frac{d}{df}\operatorname{tr}J_*(f)\big|_{f=f_h}\neq0$. The determinant condition is $\det J_*(f_h)>0$. A *limit cycle* is an isolated periodic orbit, and a *Hopf bifurcation* at $f_h$ means that a family of limit cycles branches from $\mathbf E_S$ as $f$ passes through $f_h$.

**First Lyapunov coefficient.** Set $x=G-G_*$ and $y=T-T_*$. At $(\mathbf E_S,f=f_h)$, define the Taylor coefficients $a_{ij}=\frac{1}{i!\,j!}\partial_G^i\partial_T^jF_1$ and $b_{ij}=\frac{1}{i!\,j!}\partial_G^i\partial_T^jF_2$ for $1\le i+j\le3$. Put $a=a_{10}$, $b=a_{01}$, $c=b_{10}$ and $\Delta=a_{10}b_{01}-a_{01}b_{10}$. The first Lyapunov coefficient (first Lyapunov number) is

$$
\begin{aligned}
\sigma=-\frac{3\pi}{2b\,\Delta^{3/2}}\Big\{&\big[ac(a_{11}^2+a_{11}b_{02}+a_{02}b_{11})+ab(b_{11}^2+a_{20}b_{11}+a_{11}b_{02})+c^2(a_{11}a_{02}+2a_{02}b_{02})\\
&-2ac(b_{02}^2-a_{20}a_{02})-2ab(a_{20}^2-b_{20}b_{02})-b^2(2a_{20}b_{20}+b_{11}b_{20})+(bc-2a^2)(b_{11}b_{02}-a_{11}a_{20})\big]\\
&-(a^2+bc)\big[3(cb_{03}-ba_{30})+2a(a_{21}+b_{12})+(ca_{12}-bb_{21})\big]\Big\}.
\end{aligned}
$$

**Theorem.** Assume that the first Lyapunov coefficient $\sigma$ is nonzero. If a savanna equilibrium exists and the trace of its Jacobian crosses zero transversally at $f=f_h$ with positive determinant, then a Hopf bifurcation occurs at $f_h$; it is supercritical (a unique stable limit cycle) if the first Lyapunov coefficient $\sigma$ is negative and subcritical (a unique unstable cycle) if $\sigma>0$.

## Expansion

Fire couples the two isoclines nonmonotonically, and this coupling allows trace sign changes and oscillations. The source notes that it did not observe cycles for the parameter ranges it calibrated along rainfall gradients.

## Depends on

None.

## Proof depends on

None.

## Sources

- Ivric Valaire Yatat Djeumen, Yves Dumont, Anna Doizy, P. Couteron, "On the usefulness of a minimalistic model to study tree-grass biomass distributions along biogeographic gradients in the savanna biome", arXiv:2005.05654: Appendix A, Theorem 5. <https://doi.org/10.48550/arXiv.2005.05654>
- Published version: I. V. Yatat Djeumen, Y. Dumont, A. Doizy, P. Couteron, "A minimalistic model of vegetation physiognomies in the savanna biome", Ecological Modelling 440 (2021), 109381, <https://doi.org/10.1016/j.ecolmodel.2020.109381>.
