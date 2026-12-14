/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Spherical linear interpolation of quaternions

`QuaternionRotation.slerp q₀ q₁ t` is Shoemake's spherical linear interpolation from `q₀` to
`q₁`, written with the unoriented angle `InnerProductGeometry.angle q₀ q₁` of `ℍ` as a real
inner product space.

## References

- [K. Shoemake, *Animating rotation with quaternion curves* (§3.3)][shoemake1985animating]
-/

@[expose] public noncomputable section

open InnerProductGeometry Quaternion

namespace QuaternionRotation

open scoped Classical in
/-- **Spherical linear interpolation (slerp) of quaternions.** For quaternions `q₀ q₁ : ℍ` and a
real parameter `t`, let `θ = InnerProductGeometry.angle q₀ q₁`, the unoriented angle
`arccos (⟪q₀, q₁⟫ / (‖q₀‖ ‖q₁‖))` between `q₀` and `q₁` viewed as vectors of `ℝ⁴`; for unit
quaternions this is `arccos (q₀ · q₁)`. Then `slerp q₀ q₁ t = q₀` if `q₁ = q₀`, and otherwise

`slerp q₀ q₁ t = (sin ((1 - t) θ) / sin θ) • q₀ + (sin (t θ) / sin θ) • q₁`.

The source takes unit quaternions and `0 ≤ t ≤ 1`; the definition evaluates the same formula for
all quaternions and all real `t`. Division by zero is zero, so the value is `0` whenever
`q₁ ≠ q₀` and `sin θ = 0`, which happens exactly when `q₀ ≠ 0` and `q₁ = c • q₀` for a real
`c ∉ {0, 1}`; for unit quaternions that is only `q₁ = -q₀`, where the source's formula is
undefined and the source does not define slerp. The value `q₀` at `q₁ = q₀` is a convention here;
the source does not define that case.

Source: [K. Shoemake, *Animating rotation with quaternion curves*
(§3.3, p. 248)][shoemake1985animating], the second formula for Slerp, whose `q₁`, `q₂`, `u` are
`q₀`, `q₁`, `t` here, with `q₁ · q₂ = cos θ`. -/
def slerp (q₀ q₁ : ℍ) (t : ℝ) : ℍ :=
  if q₁ = q₀ then q₀ else
    (Real.sin ((1 - t) * angle q₀ q₁) / Real.sin (angle q₀ q₁)) • q₀ +
      (Real.sin (t * angle q₀ q₁) / Real.sin (angle q₀ q₁)) • q₁

end QuaternionRotation
