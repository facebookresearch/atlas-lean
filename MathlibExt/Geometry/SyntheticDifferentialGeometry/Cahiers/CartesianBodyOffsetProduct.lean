/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianBodyOffsetFactorization
import all
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianBodyOffsetFactorization

/-!
# Products in Cartesian body and offset coordinates

For the factorization `v * g⁎`, the product of two algebra automorphisms has ordinary body
`h ∘ g` and residual automorphism `v * (g⁎ * w * (g⁎)⁻¹)`. Here multiplication is the native
product of algebra equivalences, so the right-hand algebra map is applied first.
-/

public section

noncomputable section

open scoped ContDiff TensorProduct
open ContDiffTaylor

namespace SyntheticDifferentialGeometry.Cahiers

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "S(" d ")" => smoothFunctions E(d)
local notation "F(" d ", " W ")" => S(d) ⊗[ℝ] W

variable {d : ℕ} {W ι : Type*} [CommRing W] [Algebra ℝ W]

/-- Native composition of smooth Cartesian equivalences, applying `g` and then `h`. -/
def smoothCartesianEquivTrans (g h : SmoothCartesianEquiv d) : SmoothCartesianEquiv d :=
  ⟨g.val.trans h.val, h.property.1.comp g.property.1, g.property.2.comp h.property.2⟩

/-- The underlying ordinary map of `smoothCartesianEquivTrans`. -/
@[simp]
theorem smoothCartesianEquivTrans_apply (g h : SmoothCartesianEquiv d) (x : E(d)) :
    (smoothCartesianEquivTrans g h).val x = h.val (g.val x) := by rfl

local notation "B(" g ")" => smoothBodyTensorEquiv (W := W) (Subtype.val g)
  (And.left (Subtype.property g)) (And.right (Subtype.property g))

/-- Smooth thickening is contravariant: the product of the two pullbacks is pullback along
`g` followed by `h` in the ordinary direction. -/
theorem smoothBodyTensorEquiv_trans (g h : SmoothCartesianEquiv d) :
    B(smoothCartesianEquivTrans g h) = B(g) * B(h) := by
  have hp : (B(smoothCartesianEquivTrans g h)).toAlgHom = (B(g)).toAlgHom.comp (B(h)).toAlgHom := by
    simp only [smoothBodyTensorEquiv_toAlgHom]
    apply Algebra.TensorProduct.ext'
    intro f w
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    apply congrArg (fun s : S(d) ↦ s ⊗ₜ[ℝ] w)
    apply Subtype.ext
    funext x
    simp only [smoothPullback_apply, smoothCartesianEquivTrans_apply]
  apply AlgEquiv.ext
  intro z
  exact AlgHom.congr_fun hp z

/-- The native algebra product of coefficient-fixed maps again fixes the coefficient inclusion. -/
def coefficientFixedAutProduct (u v : CoefficientFixedAut d W) : CoefficientFixedAut d W :=
  ⟨u.val * v.val, by
    change (u.val.toAlgHom.comp v.val.toAlgHom).comp _ = _
    rw [AlgHom.comp_assoc, v.property, u.property]⟩

/-- Forgetting coefficient fixation gives the native product of algebra equivalences. -/
@[simp]
theorem coefficientFixedAutProduct_val (u v : CoefficientFixedAut d W) :
    (coefficientFixedAutProduct u v).val = u.val * v.val := by rfl

variable (α : W →ₐ[ℝ] ℝ) [Finite ι] (basis : Module.Basis ι ℝ W)
variable (hα : RingHom.ker α.toRingHom ^ (1 + 1) = ⊥)

/-- The inverse factorization equivalence reassembles the actual pair of factors. -/
theorem coefficientFixedAutFactorEquiv_symm_apply
    (g : SmoothCartesianEquiv d) (v : identityBodyAut α d) :
    (coefficientFixedAutFactorEquiv α basis hα).symm (g, v) =
      coefficientFixedAutOfFactors α g v := by rfl

/-- The literal factors of the native product. Compose ordinary bodies in the opposite order
from algebra composition. Multiply the first residual by the conjugate of the second residual
under the first body's thickening. -/
theorem coefficientFixedAutFactorEquiv_product (u v : CoefficientFixedAut d W) :
    let e := coefficientFixedAutFactorEquiv α basis hα
    let p := e u
    let q := e v
    e (coefficientFixedAutProduct u v) =
      (smoothCartesianEquivTrans p.1 q.1,
        p.2 * identityBodyConj α p.1.val p.1.property.1 p.1.property.2 q.2) := by
  intro e p q
  let r := smoothCartesianEquivTrans p.1 q.1
  let w := p.2 * identityBodyConj α p.1.val p.1.property.1 p.1.property.2 q.2
  have hr : coefficientFixedAutProduct u v = e.symm (r, w) := by
    apply Subtype.ext
    have he : e.symm (r, w) = coefficientFixedAutOfFactors α r w :=
      coefficientFixedAutFactorEquiv_symm_apply α basis hα r w
    rw [he, coefficientFixedAutProduct_val, coefficientFixedAutOfFactors_val,
      smoothBodyTensorEquiv_trans]
    have hu : p.2.val * B(p.1) = u.val := coefficientFixedAutOffset_mul_body α basis hα u
    have hv : q.2.val * B(q.1) = v.val := coefficientFixedAutOffset_mul_body α basis hα v
    rw [← hu, ← hv]
    change (p.2.val * B(p.1)) * (q.2.val * B(q.1)) =
      (p.2.val * (identityBodyConj α p.1.val p.1.property.1 p.1.property.2 q.2).val) *
        (B(p.1) * B(q.1))
    rw [identityBodyConj_val]
    simp [mul_assoc]
  change e (coefficientFixedAutProduct u v) = (r, w)
  rw [hr, Equiv.apply_symm_apply]

end SyntheticDifferentialGeometry.Cahiers
