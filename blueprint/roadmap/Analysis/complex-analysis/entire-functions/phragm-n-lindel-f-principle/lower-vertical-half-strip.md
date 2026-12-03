# Phragmén–Lindelöf principle

**Phragmén–Lindelöf principle** in the vertical half-strip
`U = Ioo a b ×ℂ Iio T = {w : ℂ | a < re w < b, im w < T}`, the mirror image of
`PhragmenLindelof.upper_vertical_half_strip`. Let `f : ℂ → E` be a function such that

* `f` is differentiable on `U` and continuous on its closure;
* `f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 U] fun w ↦ exp (B * exp (c * |im w|))` for some `B` and
  some `c < π / (b - a)`, that is, `‖f w‖ ≤ A * exp (B * exp (c * |im w|))` on `U` for some `A`
  once `|im w|` is large enough;
* `‖f w‖ ≤ M` on the two vertical sides `re w = a` and `re w = b` (where `im w ≤ T`) and on the
  top edge `im w = T` (where `a ≤ re w ≤ b`).

Then `‖f w‖ ≤ M` on the closed half-strip `{w : ℂ | a ≤ re w ≤ b, im w ≤ T}`. The proof applies
`PhragmenLindelof.upper_vertical_half_strip` to `w ↦ f (-w)`.
