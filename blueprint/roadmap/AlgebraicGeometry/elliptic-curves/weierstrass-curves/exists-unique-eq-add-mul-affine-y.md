# The decomposition `f = p(x) + q(x) y`

Let `W` be a Weierstrass curve over a commutative
ring `R`. Every element `f` of the affine coordinate ring `A_W` is `p(x) + q(x) y` for a unique pair
of polynomials `p, q ∈ R[x]`. This restates Mathlib's basis `{1, y}` of `A_W` over `R[x]`
(`WeierstrassCurve.Affine.CoordinateRing.basis`). The source works over a field with `Δ_W ≠ 0`;
neither is used.

Mathlib's basis is the source of this statement; for context, J. S. Milne, *Elliptic Curves*,
second edition, World Scientific, 2021, author's version <https://jmilne.org/math/Books/EC2.pdf>,
Chapter II, §1, p. 47, uses the bases `{1, x}` and `{1, x, y}` of `L(2[O])` and `L(3[O])` over a
field for a nonsingular curve.
