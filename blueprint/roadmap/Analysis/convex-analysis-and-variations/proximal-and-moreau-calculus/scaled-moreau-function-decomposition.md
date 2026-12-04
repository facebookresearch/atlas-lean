# Scaled Moreau decomposition for a convex function and its conjugate

For f∈Γ0(H), its Hilbert conjugate g, λ>0 and z∈H, prox_(λf)(z)+λ prox_(g/λ)(z/λ)=z.

## Proof sketch

Let x=prox_(λf)(z) and a=(z-x)/λ. The proximal characterization gives a∈∂f(x), so conjugate inversion gives x∈∂g(a). Since z/λ-a=x/λ, the same characterization applied to g with parameter1/λ gives a=prox_(g/λ)(z/λ). Substitute into z=x+λa.

## Depends on

- [The proximal map of a lower semicontinuous convex function](../moreau-decomposition/proximal-map-of-a-convex-function.md)
- [Hilbert conjugation is Fenchel conjugation through Riesz](fenchel-young-and-hilbert-duality/hilbert-conjugate-riesz-comparison.md)

## Proof depends on

- [Hilbert conjugation preserves Γ0 and is an involution](fenchel-young-and-hilbert-duality/hilbert-conjugate-class-and-involution.md)
- [Conjugation reverses the Hilbert subgradient relation](fenchel-young-and-hilbert-duality/hilbert-subgradient-inverse-conjugate.md)
- [The subgradient and Fenchel–Young characterization of the proximal minimum](quadratic-minimization/quadratic-minimum-subgradient-characterization.md)

## Sources

- Jean-Jacques Moreau, Proximité et dualité dans un espace hilbertien, Bulletin de la Société Mathématique de France 93 (1965), 273–299 — [source edition](https://www.numdam.org/item/BSMF_1965__93__273_0/), §4.a, pp.280–281; full positive-λ rescaling of the published decomposition.
