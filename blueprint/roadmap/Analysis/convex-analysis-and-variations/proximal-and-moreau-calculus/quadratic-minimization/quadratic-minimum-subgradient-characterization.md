# The subgradient and Fenchel–Young characterization of the proximal minimum

Identify real Hilbert H with H* by Riesz. For f∈Γ0(H), λ>0 and v∈H, x is the unique quadratic minimizer iff (v-x)/λ∈∂f(x). Equivalently, with L=Riesz((v-x)/λ), f(x)+f*(L)=L(x).

## Proof sketch

For a minimizer x, test x+t(u-x),0<t≤1. Convexity of f and the expanded quadratic give f(u)≥f(x)+⟨(v-x)/λ,u-x⟩-t||u-x||²/(2λ). Let t decrease to0 to obtain the subgradient inequality; finite f(x) follows from the finite minimum. Fenchel–Young identifies this with equality. Conversely that equality supplies the affine minorant of f, and completing the square gives G(u)≥G(x)+||u-x||²/(2λ), proving the minimum and its uniqueness.

## Depends on

- [Proper lower semicontinuous convex functions](../../subdifferential-calculus/sum-rules-and-qualification/convex-functions-and-normal-cones/proper-closed-convex-function.md)
- [Subdifferential of a convex function](../../subdifferential-calculus/convex-subdifferential.md)
- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md)

## Proof depends on

- [Existence and uniqueness of the quadratic regularized minimum](quadratic-minimum-exists-unique.md)
- [Equality in Fenchel–Young is subgradient membership](../fenchel-young-and-hilbert-duality/fenchel-young-equality-subgradient.md)

## Sources

- Jean-Jacques Moreau, Proximité et dualité dans un espace hilbertien, Bulletin de la Société Mathématique de France 93 (1965), 273–299 — [source edition](https://www.numdam.org/item/BSMF_1965__93__273_0/), §4.a, full two-direction proof, pp.280–281; positive-λ rescaling.
