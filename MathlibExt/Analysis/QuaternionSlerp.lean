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

- K. Shoemake, "Animating rotation with quaternion curves", *Computer Graphics (Proceedings of
  SIGGRAPH '85)* 19(3), 245–254, 1985, §3.3, https://doi.org/10.1145/325165.325242.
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

The source's setting is unit quaternions with `q₁ ≠ ±q₀` and `0 ≤ t ≤ 1`, where `0 < θ < π`; the
definition evaluates the same formula for all quaternions and all real `t`. Division by zero is
zero, so the value is `0` whenever `q₁ ≠ q₀` and `sin θ = 0`, for instance at `q₁ = -q₀` with
`q₀ ≠ 0`, where the source leaves slerp undefined. The value `q₀` at `q₁ = q₀` is a convention
here; the source does not define that case.

Source: K. Shoemake, "Animating rotation with quaternion curves", *Computer Graphics
(Proceedings of SIGGRAPH '85)* 19(3), 245–254, 1985, §3.3 "Great arc in-betweening", p. 248,
the second formula for Slerp, with `q₁ · q₂ = cos θ`. -/
def slerp (q₀ q₁ : ℍ) (t : ℝ) : ℍ :=
  if q₁ = q₀ then q₀ else
    (Real.sin ((1 - t) * angle q₀ q₁) / Real.sin (angle q₀ q₁)) • q₀ +
      (Real.sin (t * angle q₀ q₁) / Real.sin (angle q₀ q₁)) • q₁

end QuaternionRotation
