# The proximal map is firmly nonexpansive

For f∈Γ0(H) and λ>0, P=prox_(λf) satisfies ||Pv-Pw||²≤⟨Pv-Pw,v-w⟩, hence is1-Lipschitz.

## Proof sketch

The proximal characterization gives (v-Pv)/λ∈∂f(Pv) and (w-Pw)/λ∈∂f(Pw). Monotonicity of the subdifferential rearranges to the displayed firm inequality. Cauchy–Schwarz then proves the Lipschitz bound, including the zero-difference case.

## Depends on

- [The proximal map of a lower semicontinuous convex function](../moreau-decomposition/proximal-map-of-a-convex-function.md)

## Proof depends on

- [The Hilbert subdifferential graph is monotone](hilbert-subdifferential-monotone.md)
- [The subgradient and Fenchel–Young characterization of the proximal minimum](quadratic-minimization/quadratic-minimum-subgradient-characterization.md)

## Sources

- Jean-Jacques Moreau, Proximité et dualité dans un espace hilbertien, Bulletin de la Société Mathématique de France 93 (1965), 273–299 — [source edition](https://www.numdam.org/item/BSMF_1965__93__273_0/), §5.a–5.b, pp.281–282; positive-λ rescaling.
