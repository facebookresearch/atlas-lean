# Uniqueness up to a constant for the Neumann problem for Poisson's equation

Let $U\subset\mathbb R^n$ be bounded, open and connected with $C^1$ boundary. Prescribe $f\in C(\overline U)$ and $g\in C(\partial U)$. Suppose $u,v\in C^2(\overline U)$ both satisfy

$$
-\Delta u=-\Delta v=f\quad\text{in }U,\qquad
\partial_\nu u=\partial_\nu v=g\quad\text{on }\partial U,
$$

where $\nu$ is the outward unit normal. Then $u-v$ is a single real constant on $\overline U$.

## Depends on

- [Domain with $C^k$ boundary](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Continuous derivatives up to the boundary](differentiability-up-to-the-boundary.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal derivative along a defining function](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/normal-deriv.md) — the outward unit vector is the normalized gradient of a defining function negative inside the region.
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)

## Proof depends on

- [Green's first identity](first-green-identity.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Is const of mfderiv eq zero](../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/is-const-of-mfderiv-eq-zero-2.md)
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md)

## Expansion

- Prove that a continuous function $h\ge0$ on a nonempty open set $U\subseteq\mathbb R^n$ with $\int_U h\,dx=0$ vanishes at every point of $U$ (used without proof in Hunter, 2014, proof of Theorem 2.24, p. 32).

## Related topics

- [Uniqueness for the Dirichlet problem for Poisson's equation](../maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md) — the corresponding Dirichlet uniqueness statement.

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis, June 18, 2014, §1.10.3, p. 16 (outward unit normal in boundary graph coordinates); Chapter 2, equation (2.2), p. 20; §2.5, Theorem 2.24 (Neumann assertion and proof), p. 32.
