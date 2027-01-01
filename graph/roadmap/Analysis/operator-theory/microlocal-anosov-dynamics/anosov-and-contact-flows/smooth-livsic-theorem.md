# Smooth Livšic regularity theorem

For a topologically transitive $C^\infty$ Anosov flow $\varphi_t = e^{tX}$ on a closed manifold $M$, if a smooth function $f \in C^\infty(M; \mathbb{R})$ has vanishing integral over every closed orbit, then the continuous solution $u$ of the cohomological equation $X u = f$ is $C^\infty$ on $M$.

Let $M$ be a closed smooth manifold and let $\varphi_t = e^{tX}$ be a topologically transitive $C^\infty$ Anosov flow on $M$. Suppose $f \in C^\infty(M; \mathbb{R})$ satisfies

$$
\int_0^{T_\gamma} f(\varphi_t(x_\gamma))\,dt = 0
$$

for every periodic orbit $\gamma$ of period $T_\gamma > 0$.

**Theorem (de la Llave–Marco–Moriyón).** The continuous coboundary $u$ solving $X u = f$ is smooth ($u \in C^\infty(M; \mathbb{R})$) and unique up to an additive constant.

## Expansion

A complete expansion of the smooth Livšic regularity proof should break down into:

- **Smoothness along stable and unstable leaves:** show from the convergent telescopic integrals along local stable leaves $W^s_{\mathrm{loc}}(x)$ and local unstable leaves $W^u_{\mathrm{loc}}(x)$ that $u$ is uniformly $C^\infty$ along individual weak-stable and weak-unstable leaves.
- **Journé's transverse regularity lemma:** prove that a continuous function uniformly $C^{k,\beta}$ along two transverse continuous foliations with uniformly smooth leaves is $C^{k,\beta}$ on $M$ (Journé 1988), or establish the microlocal alternative via wavefront triviality $\mathrm{WF}(u) \subseteq E_u^* \cap E_s^* = \emptyset$ from anisotropic Sobolev spaces at $\lambda = 0$.
- **Bootstrapping to $C^\infty$:** combine leafwise smoothness with Journé's lemma (or the wavefront bound) to conclude $u \in C^\infty(M)$.

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)
- [Livšic cohomological theorem for Hölder observables](holder-livsic-cohomological-theorem.md)
- [Map of class C^n between charted spaces](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-maps-between-manifolds/smooth-map-between-manifolds/map-of-class-cn.md), for the smoothness of the observable $f$ and the solution $u$.

## Proof depends on

- [Livšic cohomological theorem for Hölder observables](holder-livsic-cohomological-theorem.md)
- [Smoothness and differentiability of every finite order](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-maps-between-manifolds/smooth-map-between-manifolds/smoothness-at-every-finite-order.md), for the last step of the bootstrap, from all finite orders on $M$ to $C^\infty$.
- [Zero derivative within a closed interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md), for constancy of the difference of two solutions along each orbit segment.
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md), for uniqueness up to an additive constant on the whole manifold from a dense orbit.

## Sources

- R. de la Llave, J. M. Marco, and R. Moriyón, *Canonical perturbation theory of Anosov systems and regularity results for the Livšic cohomology equation*, Ann. of Math. (2) 123 (1986), no. 3, 537–611, Theorem 2.1, [DOI: 10.2307/1971334](https://doi.org/10.2307/1971334).
- J.-L. Journé, *A regularity lemma for functions of several variables*, Rev. Mat. Iberoam. 4 (1988), no. 2, 187–193, [DOI: 10.4171/rmi/69](https://doi.org/10.4171/rmi/69).
