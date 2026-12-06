/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianIdentityBodyConjugation

/-!
# Body and offset factorization of Cartesian automorphisms

A coefficient-fixed automorphism determines a smooth equivalence by extracting the bodies of
its forward and inverse algebra maps. On the algebra side its unique factorization applies
ordinary pullback along that body first, then an automorphism with identity body.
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

/-- Native real algebra automorphisms fixing the right tensor inclusion. -/
abbrev CoefficientFixedAut (d : ℕ) (W : Type*) [CommRing W] [Algebra ℝ W] :=
  {u : F(d, W) ≃ₐ[ℝ] F(d, W) //
    u.toAlgHom.comp Algebra.TensorProduct.includeRight = Algebra.TensorProduct.includeRight}

/-- Native equivalences of the Euclidean space that are smooth in both directions. -/
abbrev SmoothCartesianEquiv (d : ℕ) :=
  {g : E(d) ≃ E(d) // ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm}

variable (α : W →ₐ[ℝ] ℝ) [Finite ι] (basis : Module.Basis ι ℝ W)
variable (hα : RingHom.ker α.toRingHom ^ (1 + 1) = ⊥)

private theorem inverse_fixed (u : CoefficientFixedAut d W) :
    u.val.symm.toAlgHom.comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight := by
  apply AlgHom.ext
  intro w
  apply u.val.injective
  change u.val (u.val.symm (Algebra.TensorProduct.includeRight w)) =
    u.val (Algebra.TensorProduct.includeRight w)
  rw [u.val.apply_symm_apply]
  exact (AlgHom.congr_fun u.property w).symm

/-- The forward and inverse functions of the smooth body equivalence are extracted from the
forward and inverse native algebra maps, with their inverse equations proved by reduction. -/
def coefficientFixedAutBody (u : CoefficientFixedAut d W) : SmoothCartesianEquiv d := by
  let t := coefficientFixedCoordinateEquiv basis α 1 hα ⟨u.val.toAlgHom, u.property⟩
  let s := coefficientFixedCoordinateEquiv basis α 1 hα ⟨u.val.symm.toAlgHom, inverse_fixed u⟩
  have hs : Function.LeftInverse (familyBody α s) (familyBody α t) ∧
      Function.RightInverse (familyBody α s) (familyBody α t) := by
    obtain ⟨_, hs⟩ := familyBody_inverse_of_coefficientFixedEquiv α hα basis u.val u.property
    exact hs
  exact ⟨⟨familyBody α t, familyBody α s, hs.1, hs.2⟩,
    contDiff_familyBody α t, contDiff_familyBody α s⟩

/-- The body equivalence reads the actual augmented coordinate tuple. -/
theorem coefficientFixedAutBody_apply (u : CoefficientFixedAut d W) (x : E(d)) :
    (coefficientFixedAutBody α basis hα u).val x =
      familyBody α (coefficientFixedCoordinateEquiv basis α 1 hα
        ⟨u.val.toAlgHom, u.property⟩) x := by rfl

/-- The inverse body is read on the actual inverse algebra automorphism. -/
theorem coefficientFixedAutBody_symm_apply (u : CoefficientFixedAut d W) (x : E(d)) :
    ∃ hs : u.val.symm.toAlgHom.comp Algebra.TensorProduct.includeRight =
        Algebra.TensorProduct.includeRight,
      (coefficientFixedAutBody α basis hα u).val.symm x =
        familyBody α (coefficientFixedCoordinateEquiv basis α 1 hα
          ⟨u.val.symm.toAlgHom, hs⟩) x :=
  ⟨inverse_fixed u, by rfl⟩

local notation "B(" g ")" => smoothBodyTensorEquiv (W := W) (Subtype.val g)
  (And.left (Subtype.property g)) (And.right (Subtype.property g))

private theorem bodyTensor_fixed (g : SmoothCartesianEquiv d) :
    (B(g)).toAlgHom.comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight := by
  rw [smoothBodyTensorEquiv_toAlgHom]
  apply AlgHom.ext
  intro w
  change Algebra.TensorProduct.map (smoothPullback g.val g.property.1) (AlgHom.id ℝ W)
    ((1 : S(d)) ⊗ₜ[ℝ] w) = (1 : S(d)) ⊗ₜ[ℝ] w
  simp

private theorem augment_bodyTensor (g : SmoothCartesianEquiv d) :
    (familyAugmentation α d).comp (B(g)).toAlgHom =
      (smoothPullback g.val g.property.1).comp (familyAugmentation α d) := by
  rw [smoothBodyTensorEquiv_toAlgHom]
  apply AlgHom.ext
  intro z
  apply Subtype.ext
  funext x
  simp only [AlgHom.comp_apply, smoothPullback_apply, familyAugmentation_apply]
  have hz := AlgHom.congr_fun (S(d).tensorEval_comp_map
    (smoothPullback g.val g.property.1) (AlgHom.id ℝ W)
    (fun f ↦ smoothPullback_apply g.val g.property.1 f x)) z
  simpa only [AlgHom.comp_apply, AlgHom.id_apply] using congrArg α hz

private def symmBody (g : SmoothCartesianEquiv d) : SmoothCartesianEquiv d :=
  ⟨g.val.symm, g.property.2, g.property.1⟩

private theorem bodyTensor_symm (g : SmoothCartesianEquiv d) :
    (B(g))⁻¹ = B(symmBody g) :=
  smoothBodyTensorEquiv_symm g.val g.property.1 g.property.2

private theorem pullback_cancel (g : SmoothCartesianEquiv d) :
    (smoothPullback g.val g.property.1).comp (smoothPullback g.val.symm g.property.2) =
      AlgHom.id ℝ S(d) := by
  apply AlgHom.ext
  intro f
  apply Subtype.ext
  funext z
  simp only [AlgHom.comp_apply, smoothPullback_apply, Equiv.symm_apply_apply, AlgHom.id_apply]

private theorem augment_aut (u : CoefficientFixedAut d W) :
    let g := coefficientFixedAutBody α basis hα u
    (familyAugmentation α d).comp u.val.toAlgHom =
      (smoothPullback g.val g.property.1).comp (familyAugmentation α d) :=
  familyAugmentation_comp_coefficientFixedMap α basis 1 hα ⟨u.val.toAlgHom, u.property⟩

/-- The residual automorphism removes the inverse body pullback on the right; it fixes
coefficients and has identity body. -/
def coefficientFixedAutOffset (u : CoefficientFixedAut d W) : identityBodyAut α d := by
  let g := coefficientFixedAutBody α basis hα u
  refine ⟨u.val * (B(g))⁻¹, (mem_identityBodyAut α _).mpr ⟨?_, ?_⟩⟩
  · rw [bodyTensor_symm]
    change (u.val.toAlgHom.comp (B(symmBody g)).toAlgHom).comp _ = _
    rw [AlgHom.comp_assoc, bodyTensor_fixed, u.property]
  · rw [bodyTensor_symm]
    change (familyAugmentation α d).comp
      (u.val.toAlgHom.comp (B(symmBody g)).toAlgHom) = _
    rw [← AlgHom.comp_assoc, augment_aut α basis hα u, AlgHom.comp_assoc, augment_bodyTensor α]
    change (smoothPullback g.val g.property.1).comp
      ((smoothPullback g.val.symm g.property.2).comp (familyAugmentation α d)) = _
    rw [← AlgHom.comp_assoc, pullback_cancel, AlgHom.id_comp]

/-- The offset factor is literally the automorphism multiplied on the right by the inverse
of its body thickening. -/
theorem coefficientFixedAutOffset_val (u : CoefficientFixedAut d W) :
    (coefficientFixedAutOffset α basis hα u).val =
      u.val * (B(coefficientFixedAutBody α basis hα u))⁻¹ := by rfl

/-- The actual factorization applies the body pullback first and the offset on its left second. -/
theorem coefficientFixedAutOffset_mul_body (u : CoefficientFixedAut d W) :
    (coefficientFixedAutOffset α basis hα u).val * B(coefficientFixedAutBody α basis hα u) =
      u.val := by
  rw [coefficientFixedAutOffset_val, mul_assoc, inv_mul_cancel, mul_one]

/-- Assemble a native automorphism from a smooth equivalence and an identity-body offset map. -/
def coefficientFixedAutOfFactors (g : SmoothCartesianEquiv d) (v : identityBodyAut α d) :
    CoefficientFixedAut d W := by
  refine ⟨v.val * B(g), ?_⟩
  change (v.val.toAlgHom.comp (B(g)).toAlgHom).comp _ = _
  rw [AlgHom.comp_assoc, bodyTensor_fixed, ((mem_identityBodyAut α v.val).mp v.property).1]

/-- The assembled algebra automorphism is the native product in the stated order. -/
theorem coefficientFixedAutOfFactors_val (g : SmoothCartesianEquiv d) (v : identityBodyAut α d) :
    (coefficientFixedAutOfFactors α g v).val = v.val * B(g) := by rfl

private theorem body_of_factors (g : SmoothCartesianEquiv d) (v : identityBodyAut α d) :
    coefficientFixedAutBody α basis hα (coefficientFixedAutOfFactors α g v) = g := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rw [coefficientFixedAutBody_apply]
  apply WithLp.ofLp_injective 2
  funext i
  change familyBody α (coefficientFixedCoordinateEquiv basis α 1 hα
    ⟨(coefficientFixedAutOfFactors α g v).val.toAlgHom,
      (coefficientFixedAutOfFactors α g v).property⟩) x i = g.val x i
  rw [familyBody_apply, coefficientFixedCoordinateEquiv_apply, ← familyAugmentation_apply]
  let f := increment (0 : E(d)) i
  change (familyAugmentation α d (v.val ((B(g)) (f ⊗ₜ[ℝ] (1 : W))))).val x = _
  rw [show familyAugmentation α d (v.val ((B(g)) (f ⊗ₜ[ℝ] (1 : W)))) =
      familyAugmentation α d ((B(g)) (f ⊗ₜ[ℝ] (1 : W))) from
    AlgHom.congr_fun ((mem_identityBodyAut α v.val).mp v.property).2 _]
  have hz := AlgHom.congr_fun (augment_bodyTensor α g) (f ⊗ₜ[ℝ] (1 : W))
  simp only [AlgHom.comp_apply] at hz
  change (familyAugmentation α d ((B(g)).toAlgHom (f ⊗ₜ[ℝ] (1 : W)))).val x = _
  rw [hz, smoothPullback_apply, familyAugmentation_apply, Subalgebra.tensorEval_tmul,
    map_smul, map_one, smul_eq_mul, mul_one]
  change (g.val x - 0) i = g.val x i
  rw [sub_zero]

/-- The body and offset factors are unique: extraction and reassembly are inverse on native
coefficient-fixed automorphisms and on pairs of native smooth equivalences and offset maps. -/
def coefficientFixedAutFactorEquiv :
    CoefficientFixedAut d W ≃ SmoothCartesianEquiv d × identityBodyAut α d where
  toFun u := ⟨coefficientFixedAutBody α basis hα u, coefficientFixedAutOffset α basis hα u⟩
  invFun p := coefficientFixedAutOfFactors α p.1 p.2
  left_inv u := by
    apply Subtype.ext
    exact coefficientFixedAutOffset_mul_body α basis hα u
  right_inv p := by
    apply Prod.ext
    · exact body_of_factors α basis hα p.1 p.2
    · apply Subtype.ext
      change (coefficientFixedAutOffset α basis hα
        (coefficientFixedAutOfFactors α p.1 p.2)).val = p.2.val
      rw [coefficientFixedAutOffset_val, body_of_factors, coefficientFixedAutOfFactors_val,
        mul_assoc, mul_inv_cancel, mul_one]

end SyntheticDifferentialGeometry.Cahiers
