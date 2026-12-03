# Phragmén–Lindelöf principle

**Phragmén–Lindelöf principle** in the vertical half-strip
`U = Ioo a b ×ℂ Ioi T = {w : ℂ | a < re w < b, T < im w}`. Let `f : ℂ → E` be a function such that

* `f` is differentiable on `U` and continuous on its closure;
* `f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 U] fun w ↦ exp (B * exp (c * |im w|))` for some `B` and
  some `c < π / (b - a)`, that is, `‖f w‖ ≤ A * exp (B * exp (c * |im w|))` on `U` for some `A`
  once `|im w|` is large enough;
* `‖f w‖ ≤ M` on the two vertical sides `re w = a` and `re w = b` (where `T ≤ im w`) and on the
  bottom edge `im w = T` (where `a ≤ re w ≤ b`).

Then `‖f w‖ ≤ M` on the closed half-strip `{w : ℂ | a ≤ re w ≤ b, T ≤ im w}`.

The proof adapts that of `PhragmenLindelof.horizontal_strip` in
`Mathlib/Analysis/Complex/PhragmenLindelof.lean`: the function is multiplied by a weight
`exp (ε * (exp u + exp (-u)))`, `ε < 0`, with `u` affine in `w`, which decays
double-exponentially as `im w → ∞`, and the maximum modulus principle is applied on the rectangles
`(a, b) × (T, R)`, whose bottom edge is one more side carrying the boundary bound.
