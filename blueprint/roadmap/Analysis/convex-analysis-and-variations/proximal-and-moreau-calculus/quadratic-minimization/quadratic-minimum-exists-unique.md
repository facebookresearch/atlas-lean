# Existence and uniqueness of the quadratic regularized minimum

For every f∈Γ0(H), λ>0 and v∈H in a real Hilbert space, f(x)+||x-v||²/(2λ) has one finite minimizer.

## Proof sketch

Let m be its finite infimum and take finite-domain x_n with G(x_n)→m. The midpoint inequality gives ||x_n-x_k||²≤4λ((G(x_n)-m)+(G(x_k)-m)), so the sequence is Cauchy. Completeness gives a limit p; lower semicontinuity gives G(p)=m. The same midpoint gap applied to two minimizers forces them equal.

## Depends on

- [Proper lower semicontinuous convex functions](../../subdifferential-calculus/sum-rules-and-qualification/convex-functions-and-normal-cones/proper-closed-convex-function.md)
- [Real and complex Hilbert spaces](../../../hilbert-spaces/hilbert-space.md)

## Proof depends on

- [Quadratic regularization has a finite infimum and is coercive](quadratic-regularization-coercive-finite-infimum.md)
- [The midpoint gap of a quadratic regularization](quadratic-midpoint-gap.md)

## Sources

- Jean-Jacques Moreau, Proximité et dualité dans un espace hilbertien, Bulletin de la Société Mathématique de France 93 (1965), 273–299 — [source edition](https://www.numdam.org/item/BSMF_1965__93__273_0/), §3.a–3.b, p.278.
