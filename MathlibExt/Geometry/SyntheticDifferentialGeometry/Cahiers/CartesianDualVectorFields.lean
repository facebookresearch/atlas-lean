/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianBodySplitExtension
public import MathlibExt.RingTheory.DualNumber.NilpotentAugmentation
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Cartesian dual-number automorphisms and smooth vector fields

At the real dual numbers, each coordinate in the tensor augmentation ideal is a smooth scalar
coefficient times `ε`. Taken together these coefficients are a smooth Cartesian vector field.
Under this identification the section's conjugation is ordinary vector-field pullback.
-/

public section

noncomputable section

open scoped ContDiff DualNumber Manifold TensorProduct
open ContDiffTaylor

namespace SyntheticDifferentialGeometry.Cahiers

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "S(" d ")" => smoothFunctions E(d)
local notation "D" => DualNumber ℝ
local notation "F(" d ")" => S(d) ⊗[ℝ] D

/-- The real dual-number augmentation is the ordinary coefficient. -/
abbrev realDualAugmentation : D →ₐ[ℝ] ℝ := DualNumber.augmentationAlong (AlgHom.id ℝ ℝ)

/-- The basis consisting of the ordinary and infinitesimal real dual-number generators. -/
abbrev dualBasis := DualNumber.basisAlong (Module.Basis.singleton Unit ℝ)

/-- The augmentation ideal of the real dual numbers is square-zero. -/
theorem dualBound : RingHom.ker realDualAugmentation.toRingHom ^ (1 + 1) = ⊥ := by
  apply DualNumber.ker_augmentationAlong_pow_succ
  rw [pow_one, ← RingHom.injective_iff_ker_eq_bot]
  exact Function.injective_id

local notation "K(" d ")" =>
  RingHom.ker (AlgHom.toRingHom (familyAugmentation realDualAugmentation d))

private local instance (d : ℕ) : CommRing F(d) :=
  Algebra.TensorProduct.instCommRing (R := ℝ) (A := ↥S(d)) (B := D)

variable {d : ℕ}

/-- The smooth infinitesimal coefficient of a real-dual-number tensor, read in its native
base-changed basis. -/
def dualTensorEpsilonCoeff (z : F(d)) : S(d) := (dualBasis.baseChange S(d)).repr z (Sum.inr ())

/-- The smooth coefficient evaluates to the infinitesimal part of the actual tensor value. -/
@[simp]
theorem dualTensorEpsilonCoeff_apply (z : F(d)) (x : E(d)) :
    (dualTensorEpsilonCoeff z).val x = (S(d).tensorEval D x z).snd := by
  unfold dualTensorEpsilonCoeff
  rw [Subalgebra.baseChange_repr_apply_eval, DualNumber.basisAlong_repr_inr]
  simp

/-- Reading the infinitesimal coefficient identifies the actual tensor augmentation ideal
with smooth scalar functions. The inverse tensors the smooth coefficient with `ε`. -/
def dualTensorKernelEquiv : K(d) ≃+ S(d) where
  toFun z := dualTensorEpsilonCoeff z.val
  invFun f := ⟨f ⊗ₜ[ℝ] (ε : D), by
    change familyAugmentation realDualAugmentation d _ = 0
    apply Subtype.ext
    funext x
    rw [familyAugmentation_apply, Subalgebra.tensorEval_tmul, map_smul]
    simp⟩
  left_inv z := by
    apply Subtype.ext
    apply S(d).tensorEval_ext dualBasis
    intro x
    have hz : familyAugmentation realDualAugmentation d z.val = 0 := z.property
    have hfst := congrArg (fun f : S(d) ↦ f.val x) hz
    simp only [familyAugmentation_apply, DualNumber.augmentationAlong_apply, AlgHom.id_apply,
      Subalgebra.coe_zero, Pi.zero_apply] at hfst
    change S(d).tensorEval D x (dualTensorEpsilonCoeff z.val ⊗ₜ[ℝ] (ε : D)) = _
    rw [Subalgebra.tensorEval_tmul, dualTensorEpsilonCoeff_apply]
    ext <;> simp [hfst]
  right_inv f := by
    apply Subtype.ext
    funext x
    change (dualTensorEpsilonCoeff (f ⊗ₜ[ℝ] (ε : D))).val x = _
    rw [dualTensorEpsilonCoeff_apply, Subalgebra.tensorEval_tmul]
    simp
  map_add' z w := by
    apply Subtype.ext
    funext x
    simp only [dualTensorEpsilonCoeff_apply, Subalgebra.coe_add, Pi.add_apply]
    change (S(d).tensorEval D x (z.val + w.val)).snd = _
    rw [map_add, TrivSqZeroExt.snd_add]

/-- The inverse coefficient map is tensoring the smooth function with the literal generator. -/
@[simp]
theorem dualTensorKernelEquiv_symm_val (f : S(d)) :
    ((dualTensorKernelEquiv (d := d)).symm f).val = f ⊗ₜ[ℝ] (ε : D) := by rfl

/-- Ordinary smooth vector fields on the real Cartesian space in its canonical trivialization. -/
abbrev CartesianSmoothVectorField (d : ℕ) := C^∞⟮𝓘(ℝ, E(d)), E(d); 𝓘(ℝ, E(d)), E(d)⟯

/-- Assemble the infinitesimal coefficients of the offsets into an ordinary smooth vector field. -/
def dualOffsetVectorFieldEquiv : (Fin d → K(d)) ≃+ CartesianSmoothVectorField d where
  toFun t := ⟨fun x ↦ WithLp.toLp 2 (fun i ↦ (dualTensorEpsilonCoeff (t i).val).val x), by
    apply ContDiff.contMDiff
    apply contDiff_piLp'
    intro i
    exact (dualTensorEpsilonCoeff (t i).val).property⟩
  invFun V i := dualTensorKernelEquiv.symm
    ⟨fun x ↦ V x i, (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp V.contMDiff.contDiff⟩
  left_inv t := by
    funext i
    exact dualTensorKernelEquiv.symm_apply_apply (t i)
  right_inv V := by
    ext x i
    let f : S(d) := ⟨fun x ↦ V x i,
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp V.contMDiff.contDiff⟩
    exact congrArg (fun f : S(d) ↦ f.val x) (dualTensorKernelEquiv.apply_symm_apply f)
  map_add' t s := by
    ext x i
    exact congrArg (fun f : S(d) ↦ f.val x) (dualTensorKernelEquiv.map_add (t i) (s i))

/-- Coordinatewise extraction really reads the infinitesimal part at the chosen parameter. -/
@[simp]
theorem dualOffsetVectorFieldEquiv_apply (t : Fin d → K(d)) (x : E(d)) (i : Fin d) :
    dualOffsetVectorFieldEquiv t x i = (S(d).tensorEval D x (t i).val).snd :=
  dualTensorEpsilonCoeff_apply (t i).val x

/-- The inverse sends each ordinary component to the corresponding smooth function times `ε`. -/
theorem dualOffsetVectorFieldEquiv_symm_val (V : CartesianSmoothVectorField d) (i : Fin d) :
    (dualOffsetVectorFieldEquiv.symm V i).val =
      (⟨fun x ↦ V x i, (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp V.contMDiff.contDiff⟩ : S(d))
        ⊗ₜ[ℝ] (ε : D) := by
  exact dualTensorKernelEquiv_symm_val _

/-- The existing native identity-body subgroup over real dual numbers is the additive group
of ordinary smooth Cartesian vector fields. -/
def dualIdentityBodyVectorFieldEquiv :
    identityBodyAut realDualAugmentation d ≃* Multiplicative (CartesianSmoothVectorField d) :=
  (identityBodyAutOffsetEquiv realDualAugmentation dualBasis dualBound).trans
    { toFun := fun t ↦ Multiplicative.ofAdd (dualOffsetVectorFieldEquiv t.toAdd)
      invFun := fun V ↦ Multiplicative.ofAdd (dualOffsetVectorFieldEquiv.symm V.toAdd)
      left_inv := fun t ↦ congrArg Multiplicative.ofAdd
        (dualOffsetVectorFieldEquiv.symm_apply_apply t.toAdd)
      right_inv := fun V ↦ congrArg Multiplicative.ofAdd
        (dualOffsetVectorFieldEquiv.apply_symm_apply V.toAdd)
      map_mul' := fun _ _ ↦ congrArg Multiplicative.ofAdd (dualOffsetVectorFieldEquiv.map_add _ _) }

/-- On automorphisms the vector components are literally the infinitesimal offset values. -/
theorem dualIdentityBodyVectorFieldEquiv_apply
    (u : identityBodyAut realDualAugmentation d) (x : E(d)) (i : Fin d) :
    (dualIdentityBodyVectorFieldEquiv u).toAdd x i =
      (S(d).tensorEval D x
        ((identityBodyAutOffsetEquiv realDualAugmentation dualBasis dualBound u).toAdd i).val
        ).snd :=
  dualOffsetVectorFieldEquiv_apply _ x i

/-- Construct the native automorphism by extended evaluation at the ordinary coordinates
plus the vector field components tensored with `ε`. -/
theorem dualIdentityBodyVectorFieldEquiv_symm_toAlgHom (V : CartesianSmoothVectorField d) :
    (dualIdentityBodyVectorFieldEquiv.symm (Multiplicative.ofAdd V)).val.toAlgHom =
      evaluateFamilyTensor dualBasis realDualAugmentation 1 dualBound
        (fun i ↦ (increment (0 : E(d)) i ⊗ₜ[ℝ] (1 : D)) +
          (dualOffsetVectorFieldEquiv.symm V i).val) :=
  identityBodyAutOffsetEquiv_symm_toAlgHom realDualAugmentation dualBasis dualBound _

private theorem fderiv_inverse_body (g : SmoothCartesianEquiv d) (x : E(d)) :
    (fderiv ℝ g.val x).inverse = fderiv ℝ g.val.symm (g.val x) := by
  have hf := (g.property.1.differentiable (by simp)).differentiableAt (x := x).hasFDerivAt
  have hh := (g.property.2.differentiable (by simp)).differentiableAt (x := g.val x).hasFDerivAt
  apply ContinuousLinearMap.inverse_eq
  · have hf' : HasFDerivAt g.val (fderiv ℝ g.val x) (g.val.symm (g.val x)) := by
      rw [g.val.symm_apply_apply]
      exact hf
    have he := (hf'.comp (g.val x) hh).fderiv
    have hfun : (g.val : E(d) → E(d)) ∘ g.val.symm = id := funext g.val.apply_symm_apply
    rw [hfun, fderiv_id] at he
    exact he.symm
  · have he := (hh.comp x hf).fderiv
    have hfun : (g.val.symm : E(d) → E(d)) ∘ g.val = id := funext g.val.symm_apply_apply
    rw [hfun, fderiv_id] at he
    exact he.symm

private theorem derivative_coord_sum (g : SmoothCartesianEquiv d) (z v : E(d)) (i : Fin d) :
    (fderiv ℝ g.val.symm z v) i =
      ∑ j : Fin d, fderiv ℝ (fun y ↦ g.val.symm y i) z (EuclideanSpace.single j 1) * v j := by
  let p : E(d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd : fderiv ℝ (fun y ↦ g.val.symm y i) z =
      p.comp (fderiv ℝ g.val.symm z) :=
    (p.hasFDerivAt.comp z
      (g.property.2.differentiable (by simp)).differentiableAt.hasFDerivAt).fderiv
  have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr v).symm
  change p (fderiv ℝ g.val.symm z v) = _
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, hd, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]

private theorem conjugation_coord (g : SmoothCartesianEquiv d)
    (u : identityBodyAut realDualAugmentation d) (x : E(d)) (i : Fin d) :
    (dualIdentityBodyVectorFieldEquiv
      (identityBodyConj realDualAugmentation g.val g.property.1 g.property.2 u)).toAdd x i =
      ∑ j : Fin d, fderiv ℝ (fun y ↦ g.val.symm y i) (g.val x) (EuclideanSpace.single j 1) *
        (dualIdentityBodyVectorFieldEquiv u).toAdd (g.val x) j := by
  simp only [dualIdentityBodyVectorFieldEquiv_apply]
  rw [identityBodyConj_offset_val realDualAugmentation g.val g.property.1 g.property.2
    dualBasis dualBound u i]
  have hmap (a : F(d)) : S(d).tensorEval D x (Algebra.TensorProduct.map
      (smoothPullback g.val g.property.1) (AlgHom.id ℝ D) a) = S(d).tensorEval D (g.val x) a :=
    AlgHom.congr_fun (S(d).tensorEval_comp_map (smoothPullback g.val g.property.1)
      (AlgHom.id ℝ D) (fun f ↦ smoothPullback_apply g.val g.property.1 f x)) a
  simp only [map_sum, map_mul, Subalgebra.tensorEval_tmul, hmap, TrivSqZeroExt.snd_sum,
    bodyJacobianEntry_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [smul_eq_mul]

/-- Under extraction of the infinitesimal coefficients, the native section action is the
Mathlib pullback of vector fields along the ordinary body. -/
theorem dualIdentityBodyVectorFieldEquiv_conjAct (g : (smoothCartesianPerm d)ᵐᵒᵖ)
    (u : identityBodyAut realDualAugmentation d) (x : E(d)) :
    (dualIdentityBodyVectorFieldEquiv
      ((cartesianBodySplitting realDualAugmentation dualBasis dualBound).conjAct g u)).toAdd x =
        VectorField.pullback ℝ g.unop.val (dualIdentityBodyVectorFieldEquiv u).toAdd x := by
  rw [cartesianBodySplitting_conjAct, VectorField.pullback, fderiv_inverse_body g.unop x]
  apply WithLp.ofLp_injective 2
  funext i
  exact (conjugation_coord g.unop u x i).trans
    (derivative_coord_sum g.unop (g.unop.val x)
      ((dualIdentityBodyVectorFieldEquiv u).toAdd (g.unop.val x)) i).symm

end SyntheticDifferentialGeometry.Cahiers
