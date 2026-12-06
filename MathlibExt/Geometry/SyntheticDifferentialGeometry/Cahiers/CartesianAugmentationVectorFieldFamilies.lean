/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianBodySplitExtension
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.VectorField
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Smooth vector-field families over a square-zero Cartesian augmentation

For a real coefficient algebra whose augmentation ideal is square-zero, a chosen finite basis
of the ideal gives one ordinary smooth Cartesian vector field per basis element. The fields
read the ideal coefficients of the coordinate displacements of an identity-body automorphism.
The inverse forms the tensor sum of smooth component functions with the included ideal basis.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct
open ContDiffTaylor

namespace SyntheticDifferentialGeometry.Cahiers

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "S(" d ")" => smoothFunctions E(d)
local notation "F(" d ", " W ")" => S(d) ⊗[ℝ] W
local notation "VF(" d ")" => C^∞⟮𝓘(ℝ, E(d)), E(d); 𝓘(ℝ, E(d)), E(d)⟯

variable {W ι : Type*} [CommRing W] [Algebra ℝ W] {d : ℕ}
variable (α : W →ₐ[ℝ] ℝ)

local notation "I" => RingHom.ker (AlgHom.toRingHom α)
local notation "K(" d ")" => RingHom.ker (AlgHom.toRingHom (familyAugmentation α d))

private local instance (d : ℕ) : CommRing F(d, W) :=
  Algebra.TensorProduct.instCommRing (R := ℝ) (A := ↥S(d)) (B := W)

private def augmentationSplit : W ≃ₗ[ℝ] ℝ × I where
  toFun w := (α w, ⟨w - algebraMap ℝ W (α w), by
    change α (w - algebraMap ℝ W (α w)) = 0
    rw [map_sub, α.commutes, Algebra.algebraMap_self_apply, sub_self]⟩)
  invFun p := p.2.val + algebraMap ℝ W p.1
  left_inv w := sub_add_cancel _ _
  right_inv p := by
    have hz : α p.2.val = 0 := p.2.property
    have hbody : α (p.2.val + algebraMap ℝ W p.1) = p.1 := by
      rw [map_add, hz, α.commutes, zero_add, Algebra.algebraMap_self_apply]
    refine Prod.ext hbody (Subtype.ext ?_)
    change p.2.val + algebraMap ℝ W p.1 - algebraMap ℝ W (α (p.2.val + algebraMap ℝ W p.1)) = _
    rw [hbody, add_sub_cancel_right]
  map_add' w v := by
    refine Prod.ext (map_add α w v) (Subtype.ext ?_)
    change w + v - algebraMap ℝ W (α (w + v)) =
      w - algebraMap ℝ W (α w) + (v - algebraMap ℝ W (α v))
    rw [map_add α, map_add (algebraMap ℝ W)]
    abel
  map_smul' c w := by
    refine Prod.ext (α.toLinearMap.map_smul c w) (Subtype.ext ?_)
    have hw : α (c • w) = c * α w := α.toLinearMap.map_smul c w
    change c • w - algebraMap ℝ W (α (c • w)) = c • (w - algebraMap ℝ W (α w))
    rw [hw, map_mul, smul_sub, Algebra.smul_def c (algebraMap ℝ W (α w))]

variable (basis : Module.Basis ι ℝ (RingHom.ker α.toRingHom))

/-- The unit together with the included augmentation-ideal basis is a basis of the coefficient
algebra. The splitting subtracts the scalar part supplied by the augmentation. -/
def augmentationUnitBasis (aug : W →ₐ[ℝ] ℝ)
    (b : Module.Basis ι ℝ (RingHom.ker aug.toRingHom)) : Module.Basis (Unit ⊕ ι) ℝ W := by
  exact ((Module.Basis.singleton Unit ℝ).prod b).map (augmentationSplit aug).symm

private def idealCoord (aug : W →ₐ[ℝ] ℝ)
    (b : Module.Basis ι ℝ (RingHom.ker aug.toRingHom)) (a : ι) : W →ₗ[ℝ] ℝ :=
  (b.coord a).comp ((LinearMap.snd ℝ ℝ (RingHom.ker aug.toRingHom)).comp
    (augmentationSplit aug).toLinearMap)

private theorem idealCoord_coe (a : ι) (w : I) :
    idealCoord α basis a w.val = basis.repr w a := by
  have hw : α w.val = 0 := w.property
  have hs : (augmentationSplit α w.val).2 = w := by
    apply Subtype.ext
    change w.val - algebraMap ℝ W (α w.val) = w.val
    rw [hw, map_zero, sub_zero]
  exact congrArg (basis.coord a) hs

private def tensorIdealCoeff (a : ι) (z : F(d, W)) : S(d) :=
  ((augmentationUnitBasis α basis).baseChange S(d)).repr z (Sum.inr a)

private theorem tensorIdealCoeff_apply (a : ι) (z : F(d, W)) (x : E(d)) :
    (tensorIdealCoeff α basis a z).val x = idealCoord α basis a (S(d).tensorEval W x z) := by
  unfold tensorIdealCoeff
  rw [Subalgebra.baseChange_repr_apply_eval]
  simp only [augmentationUnitBasis, Module.Basis.map_repr, LinearEquiv.symm_symm]
  rfl

/-- Evaluating a tensor in the Cartesian augmentation ideal gives a coefficient in the
original augmentation ideal. -/
theorem tensorAugmentationIdeal_eval_mem (z : K(d)) (x : E(d)) :
    S(d).tensorEval W x z.val ∈ I := by
  change α (S(d).tensorEval W x z.val) = 0
  rw [← familyAugmentation_apply]
  have hz : familyAugmentation α d z.val = 0 := z.property
  rw [hz]
  rfl

variable [Fintype ι]

private def fieldComponent (V : ι → VF(d)) (a : ι) (i : Fin d) : S(d) :=
  ⟨fun x ↦ V a x i, (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (V a).contMDiff.contDiff⟩

private def offsetsToFields : (Fin d → K(d)) ≃+ (ι → VF(d)) where
  toFun t a := ⟨fun x ↦ WithLp.toLp 2 (fun i ↦ (tensorIdealCoeff α basis a (t i).val).val x), by
    apply ContDiff.contMDiff
    apply contDiff_piLp'
    intro i
    exact (tensorIdealCoeff α basis a (t i).val).property⟩
  invFun V i := ⟨∑ a, fieldComponent V a i ⊗ₜ[ℝ] (basis a).val, by
    change familyAugmentation α d _ = 0
    apply Subtype.ext
    funext x
    rw [familyAugmentation_apply]
    simp only [map_sum, Subalgebra.tensorEval_tmul, map_smul]
    apply Finset.sum_eq_zero
    intro a _
    have ha : α (basis a).val = 0 := (basis a).property
    rw [ha, smul_zero]⟩
  left_inv t := by
    funext i
    apply Subtype.ext
    apply S(d).tensorEval_ext (augmentationUnitBasis α basis)
    intro x
    let w : I := ⟨S(d).tensorEval W x (t i).val, tensorAugmentationIdeal_eval_mem α (t i) x⟩
    change S(d).tensorEval W x (∑ a, tensorIdealCoeff α basis a (t i).val ⊗ₜ[ℝ] (basis a).val)
      = w.val
    simp only [map_sum, Subalgebra.tensorEval_tmul, tensorIdealCoeff_apply]
    change ∑ a, idealCoord α basis a w.val • (basis a).val = w.val
    simp only [idealCoord_coe]
    let incl : I →ₗ[ℝ] W := ((RingHom.ker α.toRingHom).subtype.restrictScalars ℝ)
    change (∑ a, basis.repr w a • incl (basis a)) = incl w
    simp_rw [← map_smul]
    rw [← map_sum, basis.sum_repr]
  right_inv V := by
    classical
    ext a x i
    change (tensorIdealCoeff α basis a (∑ b, fieldComponent V b i ⊗ₜ[ℝ] (basis b).val)).val x = _
    rw [tensorIdealCoeff_apply]
    simp only [map_sum, Subalgebra.tensorEval_tmul, map_smul, idealCoord_coe,
      Module.Basis.repr_self, Finsupp.single_apply]
    simp [fieldComponent, smul_eq_mul]
    rfl
  map_add' t s := by
    ext a x i
    change (tensorIdealCoeff α basis a ((t i).val + (s i).val)).val x = _
    simp only [tensorIdealCoeff_apply, map_add]
    rfl

variable (bound : RingHom.ker α.toRingHom ^ (1 + 1) = ⊥)

private def nativeOffsets : identityBodyAut α d ≃* Multiplicative (Fin d → K(d)) :=
  identityBodyAutOffsetEquiv (d := d) α (augmentationUnitBasis α basis) bound

/-- For a square-zero augmentation ideal with a chosen finite real basis, the native Cartesian
identity-body automorphisms form the additive group of smooth vector fields indexed by that
basis, written multiplicatively. -/
def identityBodyVectorFieldFamilyEquiv : identityBodyAut α d ≃* Multiplicative (ι → VF(d)) :=
  (nativeOffsets (d := d) α basis bound).trans
    (AddEquiv.toMultiplicative (offsetsToFields (d := d) α basis))

/-- Each component is the corresponding ideal-basis coefficient of the native coordinate
image minus the ordinary coordinate, evaluated at the chosen point. -/
theorem identityBodyVectorFieldFamilyEquiv_apply (u : identityBodyAut α d) (a : ι)
    (x : E(d)) (i : Fin d) :
    (identityBodyVectorFieldFamilyEquiv α basis bound u).toAdd a x i =
      basis.repr ⟨S(d).tensorEval W x
        ((identityBodyAutOffsetEquiv α (augmentationUnitBasis α basis) bound u).toAdd i).val,
        tensorAugmentationIdeal_eval_mem α _ x⟩ a := by
  change (tensorIdealCoeff α basis a
    ((identityBodyAutOffsetEquiv α (augmentationUnitBasis α basis) bound u).toAdd i).val).val x = _
  rw [tensorIdealCoeff_apply]
  let z := (identityBodyAutOffsetEquiv α (augmentationUnitBasis α basis) bound u).toAdd i
  exact idealCoord_coe α basis a
    ⟨S(d).tensorEval W x z.val, tensorAugmentationIdeal_eval_mem α z x⟩

/-- The inverse is native extended Taylor evaluation at each ordinary coordinate plus the tensor
sum of the smooth vector-field components with the included ideal basis vectors. -/
theorem identityBodyVectorFieldFamilyEquiv_symm_toAlgHom (V : ι → VF(d)) :
    ((identityBodyVectorFieldFamilyEquiv α basis bound).symm
        (Multiplicative.ofAdd V)).val.toAlgHom =
      evaluateFamilyTensor (augmentationUnitBasis α basis) α 1 bound (fun i ↦
        (increment (0 : E(d)) i ⊗ₜ[ℝ] (1 : W)) + ∑ a,
          (⟨fun x ↦ V a x i,
            (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (V a).contMDiff.contDiff⟩ : S(d))
            ⊗ₜ[ℝ] (basis a).val) :=
  identityBodyAutOffsetEquiv_symm_toAlgHom α (augmentationUnitBasis α basis) bound _

private theorem inverse_body_derivative (g : SmoothCartesianEquiv d) (x : E(d)) :
    (fderiv ℝ g.val x).inverse = fderiv ℝ g.val.symm (g.val x) := by
  have hg := (g.property.1.differentiable (by simp)).differentiableAt (x := x).hasFDerivAt
  have hh := (g.property.2.differentiable (by simp)).differentiableAt (x := g.val x).hasFDerivAt
  apply ContinuousLinearMap.inverse_eq
  · have hg' : HasFDerivAt g.val (fderiv ℝ g.val x) (g.val.symm (g.val x)) := by
      rwa [g.val.symm_apply_apply]
    have he := (hg'.comp (g.val x) hh).fderiv
    rwa [show (g.val : E(d) → E(d)) ∘ g.val.symm = id from funext g.val.apply_symm_apply,
      fderiv_id, eq_comm] at he
  · have he := (hh.comp x hg).fderiv
    rwa [show (g.val.symm : E(d) → E(d)) ∘ g.val = id from funext g.val.symm_apply_apply,
      fderiv_id, eq_comm] at he

private theorem derivative_apply_coord (g : SmoothCartesianEquiv d) (x v : E(d)) (i : Fin d) :
    (fderiv ℝ g.val.symm x v) i =
      ∑ j : Fin d, fderiv ℝ (fun y ↦ g.val.symm y i) x (EuclideanSpace.single j 1) * v j := by
  let p : E(d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd : fderiv ℝ (fun y ↦ g.val.symm y i) x = p.comp (fderiv ℝ g.val.symm x) :=
    (p.hasFDerivAt.comp x
      (g.property.2.differentiable (by simp)).differentiableAt.hasFDerivAt).fderiv
  have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr v).symm
  change p (fderiv ℝ g.val.symm x v) = _
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, hd, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]

/-- For a square-zero augmentation with a chosen finite real ideal basis, the native split
conjugation along a smooth Cartesian body equivalence is ordinary vector-field pullback in
each basis component. -/
theorem identityBodyVectorFieldFamilyEquiv_conjAct (g : (smoothCartesianPerm d)ᵐᵒᵖ)
    (u : identityBodyAut α d) (a : ι) (x : E(d)) :
    (identityBodyVectorFieldFamilyEquiv α basis bound
        ((cartesianBodySplitting α (augmentationUnitBasis α basis) bound).conjAct g u)).toAdd a x =
      VectorField.pullback ℝ g.unop.val
        ((identityBodyVectorFieldFamilyEquiv α basis bound u).toAdd a) x := by
  rw [cartesianBodySplitting_conjAct, VectorField.pullback, inverse_body_derivative g.unop x]
  apply WithLp.ofLp_injective 2
  funext i
  rw [derivative_apply_coord g.unop]
  let B := augmentationUnitBasis α basis
  let t := (identityBodyAutOffsetEquiv α B bound u).toAdd
  change (tensorIdealCoeff α basis a ((identityBodyAutOffsetEquiv α B bound
    (identityBodyConj α g.unop.val g.unop.property.1 g.unop.property.2 u)).toAdd i).val).val x =
      ∑ j : Fin d, _ * (tensorIdealCoeff α basis a (t j).val).val (g.unop.val x)
  rw [tensorIdealCoeff_apply, identityBodyConj_offset_val]
  have hp (z : F(d, W)) : S(d).tensorEval W x (Algebra.TensorProduct.map
      (smoothPullback g.unop.val g.unop.property.1) (AlgHom.id ℝ W) z) =
      S(d).tensorEval W (g.unop.val x) z :=
    AlgHom.congr_fun (tensorEval_comp_map_smoothPullback g.unop.val g.unop.property.1
      (AlgHom.id ℝ W) x) z
  simp only [map_sum, map_mul, Subalgebra.tensorEval_tmul, hp, bodyJacobianEntry_apply,
    tensorIdealCoeff_apply, Algebra.smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  rfl

end SyntheticDifferentialGeometry.Cahiers
