/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.LieRinehartAlgebra.DegreeTwoScalarLeibniz

/-!
# The Lie–Rinehart Leibniz rule for two one-cochains

Exchanging the blocks in a wedge of a two-cochain and a one-cochain has sign
`(-1)^(2 * 1) = 1`. The coboundary of the wedge of two one-cochains, in contrast,
has a minus sign in the term that differentiates the second one-cochain.
-/

public section

open scoped LieRing

namespace LieRinehartCohomology

section Wedge

variable {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]

/-- The `2 × 1` wedge is the native shuffle wedge with the blocks exchanged. This
exchange has even sign, so the same alternating form is obtained by `wedge₁₂`. -/
noncomputable def wedge₂₁ (ω : TwoCochain A L) (α : OneCochain A L) : ThreeCochain A L :=
  wedge₁₂ α ω

/-- The ordered `2 × 1` shuffle terms have signs `+, −, +` on pairs `(x,y)`, `(x,z)`,
and `(y,z)`, without a normalization factor. -/
@[simp] lemma wedge₂₁_apply (ω : TwoCochain A L) (α : OneCochain A L) (x y z : L) :
    wedge₂₁ ω α ![x, y, z] = ω ![x, y] * α z - ω ![x, z] * α y + ω ![y, z] * α x := by
  rw [wedge₂₁, wedge₁₂_apply]
  ring

end Wedge

variable (R : Type*) [CommRing R] {A L : Type*} [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieAlgebra R L]
  [LieRinehartAlgebra R A L]

/-- The degree-two coboundary of `α ∧ β` is `d₁₂ α ∧ β − α ∧ d₁₂ β`.
On an ordered triple the anchor terms split by the coefficient Leibniz rule,
and the signed bracket terms split by the two factors in `wedge₁₁`. -/
lemma d₂₃_wedge₁₁ (α β : OneCochain A L) :
    d₂₃ R (wedge₁₁ α β) = wedge₂₁ (d₁₂ R α) β - wedge₁₂ α (d₁₂ R β) := by
  apply threeCochain_ext
  intro x y z
  simp only [d₂₃_apply, sub_apply, wedge₂₁_apply, wedge₁₂_apply, d₁₂_apply, wedge₁₁_apply,
    lie_sub, LieRinehartRing.leibniz_mul_right, smul_eq_mul]
  ring

end LieRinehartCohomology
