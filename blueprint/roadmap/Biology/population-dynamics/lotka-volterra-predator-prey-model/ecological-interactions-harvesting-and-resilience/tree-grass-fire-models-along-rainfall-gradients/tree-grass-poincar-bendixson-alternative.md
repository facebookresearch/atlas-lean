# Tree–grass Poincaré–Bendixson alternative

This page concerns the long-term behaviour of a planar tree–grass model with fire when none of its equilibria (desert, grassland, forest or savanna) is stable. It asks what the solutions can do in that situation.

**Model.** Let $G$ and $T$ be grass and tree biomass under mean annual rainfall $\mathbf W$ and targeted fire frequency $f\ge0$:

$$
\begin{aligned}
\frac{dG}{dt}&=g_G(\mathbf W)\,G\Big(1-\frac{G}{K_G(\mathbf W)}\Big)-\delta_GG-\eta_{TG}(\mathbf W)\,TG-\lambda_{fG}(\mathbf W)\,fG,\\
\frac{dT}{dt}&=g_T(\mathbf W)\,T\Big(1-\frac{T}{K_T(\mathbf W)}\Big)-\delta_TT-f\,\vartheta(T)\,\omega(G)\,T,
\end{aligned}
$$

with $g_X(\mathbf W)=\gamma_X\mathbf W/(b_X+\mathbf W)$ ($X=G,T$), fire intensity $\omega(G)=G^2/(G^2+\alpha^2)$ and tree fire sensitivity $\vartheta(T)=\lambda_{fT}^{\min}+(\lambda_{fT}^{\max}-\lambda_{fT}^{\min})e^{-pT}$. Here $g_X(\mathbf W)$ is the growth rate of biomass $X$ at rainfall $\mathbf W$, with maximal rate $\gamma_X$ and half-saturation rainfall $b_X$. $K_G(\mathbf W)$ and $K_T(\mathbf W)$ are the carrying capacities of grass and tree biomass, and $\delta_G$ and $\delta_T$ are the rates of grass and tree biomass loss to herbivory (grazing, browsing) or human action. $\lambda_{fG}(\mathbf W)$ is the fire-induced grass mortality, and $\eta_{TG}(\mathbf W)$ is the effect of tree biomass on grass biomass. $\alpha$ is the grass biomass at which fire intensity is half its maximum. $\lambda_{fT}^{\max}$ is the maximal portion of tree biomass lost to fire in open vegetation, and $\lambda_{fT}^{\min}$ is the minimal portion lost when tree biomass is very large. $p$ is the rate at which tree fire sensitivity decays with tree biomass.

The parameters $\gamma_X$, $b_X$, $K_X(\mathbf W)$, $\delta_X$, $\lambda_{fG}(\mathbf W)$, $\alpha$, $p$ and $\lambda_{fT}^{\min}$ are positive, and $\lambda_{fT}^{\max}\ge\lambda_{fT}^{\min}$. The closed quadrant $G,T\ge0$ is then invariant, and every solution in it is bounded: the tree loss terms are nonnegative, so $T(t)\le\max(T(0),K_T(\mathbf W))$, and once $T$ is bounded the logistic term bounds $G$.

An *equilibrium* is a point $(G,T)$ with $G,T\ge0$ at which both right-hand sides vanish. It is *hyperbolic* when no eigenvalue of the Jacobian matrix of the right-hand sides at that point has zero real part. It is *unstable* when it is not stable, that is, when some solutions starting arbitrarily close to it leave a fixed neighbourhood of it. A hyperbolic equilibrium with one negative and one positive eigenvalue is a *saddle*, and its *stable manifold* is the set of initial points whose solutions converge to it. A *periodic orbit* is a closed, non-constant trajectory, and a solution *converges to* it when the solution's distance to the orbit tends to zero as $t\to\infty$. A *homoclinic cycle* is a trajectory that leaves an equilibrium and returns to it, and a *heteroclinic cycle* is a closed chain of trajectories joining equilibria.

**Theorem.** Assume that every equilibrium is hyperbolic. If every equilibrium is unstable, then either every solution that starts in the open quadrant $G,T>0$ off the stable manifolds of the saddle equilibria does converge to a periodic orbit or the system has a homoclinic or heteroclinic cycle.

## Expansion

Fire couples the two isoclines nonmonotonically, and this coupling allows trace sign changes and oscillations. The source notes that it did not observe cycles for the parameter ranges it calibrated along rainfall gradients.

The statement above sharpens the source's: Theorem 4 says that if every equilibrium is unstable, then either all solutions converge to a periodic orbit or there is a homoclinic or heteroclinic cycle. Solutions on the stable manifold of a saddle converge to that saddle, so the alternative can hold only off those manifolds, and the Poincaré–Bendixson argument it rests on needs hyperbolic equilibria; hence the added hyperbolicity hypothesis and the restriction to solutions off the saddles' stable manifolds.

## Depends on

None.

## Proof depends on

- [Poincaré–Bendixson theorem](../../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)

## Sources

- Ivric Valaire Yatat Djeumen, Yves Dumont, Anna Doizy, P. Couteron, "On the usefulness of a minimalistic model to study tree-grass biomass distributions along biogeographic gradients in the savanna biome", arXiv:2005.05654: Appendix A, Theorem 4. <https://doi.org/10.48550/arXiv.2005.05654>
- Published version: I. V. Yatat Djeumen, Y. Dumont, A. Doizy, P. Couteron, "A minimalistic model of vegetation physiognomies in the savanna biome", Ecological Modelling 440 (2021), 109381, <https://doi.org/10.1016/j.ecolmodel.2020.109381>.
