# Quadratic regularization has a finite infimum and is coercive

For real Hilbert H, f∈Γ0(H), λ>0 and v∈H, G(x)=f(x)+||x-v||²/(2λ) is coercive and has a real finite infimum.

## Proof sketch

Represent an affine minorant as ⟨a,x⟩+c by Riesz. Completing the square yields G(x)≥||x-(v-λa)||²/(2λ)+⟨a,v⟩+c-λ||a||²/2. This bounds the infimum below and proves coercivity. A finite-domain test point bounds the infimum above.

## Depends on

- [Proper lower semicontinuous convex functions](../../subdifferential-calculus/sum-rules-and-qualification/convex-functions-and-normal-cones/proper-closed-convex-function.md)
- [Real and complex Hilbert spaces](../../../hilbert-spaces/hilbert-space.md)

## Proof depends on

- [A proper closed convex function has an affine minorant](proper-closed-convex-affine-minorant.md)
- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md)

## Sources

- Jean-Jacques Moreau, Proximité et dualité dans un espace hilbertien, Bulletin de la Société Mathématique de France 93 (1965), 273–299 — [source edition](https://www.numdam.org/item/BSMF_1965__93__273_0/), §3.a, complete square and finite test point, p.278.
