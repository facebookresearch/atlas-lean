/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementLeftExt
public import MathlibExt.Algebra.Category.ModuleCat.RegularRightTensorUnit
public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroupAdjunction

/-!
# The regular left factor in the existing balanced tensor

For any right module, tensoring with the original regular left carrier
recovers its additive group. The comparison evaluates `m ⊗ x` as
`(op x) • m` and inserts the original ring unit in the other direction.
It is constructed through the native balanced tensor–Hom adjunction.

The original left differential is `x ↦ x*a`; the comparison carries it
to right multiplication by `a` on the coefficient. The actual double-
opposite carrier, arbitrary ring and coefficient universes are retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R] (M : ModuleCat.{max u v} Rᵐᵒᵖ)

/-- The inherited regular left carrier is projective by the native ring equivalence. -/
instance leftRegular_projective : Projective (leftRegular.{u, v} R) := by
  change Projective ((leftOppositeEquivalence.{u, v} R).functor.obj
    (rightRegular.{u, v} Rᵐᵒᵖ))
  infer_instance

/-- The original coordinate of the native left scalar action. -/
theorem leftRegular_smul_coordinate (r : R) (x : leftRegular.{u, v} R) :
    (r • x).down.unop.unop = r * x.down.unop.unop := rfl

/-- Right action, curried into the native additive Hom module of the regular left carrier. -/
def regularLeftTensorCurry :
    M ⟶ ModuleCat.BalancedTensor.groupHomObj R (leftRegular.{u, v} R)
      (coefficientGroup Rᵐᵒᵖ M) := by
  letI := ChainComplex.homGroupModule R (leftRegular.{u, v} R) (coefficientGroup Rᵐᵒᵖ M)
  apply ModuleCat.ofHom
  refine
    { toFun := fun m => AddCommGrpCat.ofHom
        { toFun := fun x => op x.down.unop.unop • m
          map_zero' := by
            change op (0 : R) • m = 0
            rw [MulOpposite.op_zero, zero_smul]
          map_add' := by
            intro x y
            change op (x.down.unop.unop + y.down.unop.unop) • m = _
            rw [MulOpposite.op_add, add_smul] }
      map_add' := ?_
      map_smul' := ?_ }
  · intro m n
    apply AddCommGrpCat.ext
    intro x
    exact smul_add (op x.down.unop.unop) m n
  · intro r m
    apply AddCommGrpCat.ext
    intro x
    simp only [ChainComplex.homGroupModule_smul_apply]
    change op x.down.unop.unop • (r • m) = op (r.unop * x.down.unop.unop) • m
    simp only [MulOpposite.op_mul, MulOpposite.op_unop, mul_smul]

/-- The curried action has its original coefficient coordinate. -/
theorem regularLeftTensorCurry_apply (m : M) (x : leftRegular.{u, v} R) :
    ((regularLeftTensorCurry R M).hom m).hom x = op x.down.unop.unop • m := rfl

/-- Evaluate the regular left factor through the existing balanced tensor adjunction. -/
def regularLeftTensorUnitHom :
    ((ModuleCat.BalancedTensor.groupBifunctor R).obj M).obj (leftRegular.{u, v} R) ⟶
      coefficientGroup Rᵐᵒᵖ M :=
  ModuleCat.BalancedTensor.groupUncurry R M (leftRegular.{u, v} R)
    (coefficientGroup Rᵐᵒᵖ M) (regularLeftTensorCurry R M).hom

/-- Pure balanced classes read as the original right action. -/
theorem regularLeftTensorUnitHom_mk (m : M) (x : leftRegular.{u, v} R) :
    letI : Module ℤ (leftRegular.{u, v} R) :=
      Module.compHom (leftRegular.{u, v} R) (algebraMap ℤ R)
    (regularLeftTensorUnitHom R M).hom
      (TensorProduct.Balanced.mk ℤ R M (leftRegular.{u, v} R) m x) =
        op x.down.unop.unop • m := rfl

/-- Insert the native double-opposite ring unit in the regular left carrier. -/
def regularLeftTensorUnitInv :
    coefficientGroup Rᵐᵒᵖ M ⟶
      ((ModuleCat.BalancedTensor.groupBifunctor R).obj M).obj (leftRegular.{u, v} R) :=
  letI : Module ℤ (leftRegular.{u, v} R) :=
    Module.compHom (leftRegular.{u, v} R) (algebraMap ℤ R)
  AddCommGrpCat.ofHom
    (((TensorProduct.Balanced.mk ℤ R M (leftRegular.{u, v} R)).flip
      (ULift.up (op (op (1 : R))))).toAddMonoidHom)

theorem regularLeftTensorUnitInv_apply (m : M) :
    letI : Module ℤ (leftRegular.{u, v} R) :=
      Module.compHom (leftRegular.{u, v} R) (algebraMap ℤ R)
    (regularLeftTensorUnitInv R M).hom m =
      TensorProduct.Balanced.mk ℤ R M (leftRegular.{u, v} R) m
        (ULift.up (op (op (1 : R)))) := rfl

/-- Inserting and reading the native unit recovers the coefficient. -/
theorem regularLeftTensorUnitInv_hom :
    regularLeftTensorUnitInv R M ≫ regularLeftTensorUnitHom R M =
      𝟙 (coefficientGroup Rᵐᵒᵖ M) := by
  letI : Module ℤ (leftRegular.{u, v} R) :=
    Module.compHom (leftRegular.{u, v} R) (algebraMap ℤ R)
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext (fun (m : M) => ?_)
  change (regularLeftTensorUnitHom R M).hom ((regularLeftTensorUnitInv R M).hom m) = m
  rw [regularLeftTensorUnitInv_apply]
  change (op (1 : R) • (m : M) : M) = (m : M)
  simp only [MulOpposite.op_one, one_smul]

/-- The original balancing equation proves the other inverse identity. -/
theorem regularLeftTensorUnitHom_inv :
    regularLeftTensorUnitHom R M ≫ regularLeftTensorUnitInv R M =
      𝟙 (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).obj (leftRegular.{u, v} R)) := by
  letI : Module ℤ (leftRegular.{u, v} R) :=
    Module.compHom (leftRegular.{u, v} R) (algebraMap ℤ R)
  apply ModuleCat.BalancedTensor.groupHom_ext R M (leftRegular.{u, v} R) _
  intro m x
  change (regularLeftTensorUnitInv R M).hom
      ((regularLeftTensorUnitHom R M).hom
        (TensorProduct.Balanced.mk ℤ R M (leftRegular.{u, v} R) m x)) =
    TensorProduct.Balanced.mk ℤ R M (leftRegular.{u, v} R) m x
  rw [regularLeftTensorUnitHom_mk, regularLeftTensorUnitInv_apply]
  have hx : x.down.unop.unop • (ULift.up (op (op (1 : R))) : leftRegular.{u, v} R) = x := by
    apply ULift.ext
    apply MulOpposite.unop_injective
    apply MulOpposite.unop_injective
    exact mul_one x.down.unop.unop
  have hb := TensorProduct.Balanced.balance ℤ R M (leftRegular.{u, v} R)
    x.down.unop.unop m (ULift.up (op (op (1 : R))))
  exact hb.trans (congrArg
    (fun y : leftRegular.{u, v} R => TensorProduct.Balanced.mk ℤ R M (leftRegular.{u, v} R) m y) hx)

/-- The actual regular-left balanced tensor unit, with both inverse identities earned. -/
def regularLeftTensorUnitIso :
    ((ModuleCat.BalancedTensor.groupBifunctor R).obj M).obj (leftRegular.{u, v} R) ≅
      coefficientGroup Rᵐᵒᵖ M where
  hom := regularLeftTensorUnitHom R M
  inv := regularLeftTensorUnitInv R M
  hom_inv_id := regularLeftTensorUnitHom_inv R M
  inv_hom_id := regularLeftTensorUnitInv_hom R M

/-- The actual left presentation differential reads as right multiplication on coefficients. -/
@[reassoc]
theorem regularLeftTensorUnitIso_differential (a : R) :
    ((ModuleCat.BalancedTensor.groupBifunctor R).obj M).map (leftDifferential.{u, v} R a) ≫
        (regularLeftTensorUnitIso R M).hom =
      (regularLeftTensorUnitIso R M).hom ≫
        AddCommGrpCat.ofHom (coefficientAction Rᵐᵒᵖ (op a) M) := by
  letI : Module ℤ (leftRegular.{u, v} R) :=
    Module.compHom (leftRegular.{u, v} R) (algebraMap ℤ R)
  apply ModuleCat.BalancedTensor.groupHom_ext R M (leftRegular.{u, v} R) _
  intro m x
  simp only [AddCommGrpCat.comp_apply, regularLeftTensorUnitIso,
    ModuleCat.BalancedTensor.groupBifunctor_obj_map_mk, regularLeftTensorUnitHom_mk]
  change op (x.down.unop.unop * a) • m = op a • (op x.down.unop.unop • m)
  rw [op_mul, mul_smul]

/-- Native right-linear coefficient maps commute with the regular-left tensor unit. -/
@[reassoc]
theorem regularLeftTensorUnitIso_coefficient {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    ((ModuleCat.BalancedTensor.groupBifunctor R).map g).app (leftRegular.{u, v} R) ≫
        (regularLeftTensorUnitIso R M').hom =
      (regularLeftTensorUnitIso R M).hom ≫
        (forget₂ (ModuleCat.{max u v} Rᵐᵒᵖ) AddCommGrpCat.{max u v}).map g := by
  letI : Module ℤ (leftRegular.{u, v} R) :=
    Module.compHom (leftRegular.{u, v} R) (algebraMap ℤ R)
  apply ModuleCat.BalancedTensor.groupHom_ext R M (leftRegular.{u, v} R) _
  intro m x
  simp only [AddCommGrpCat.comp_apply, regularLeftTensorUnitIso,
    ModuleCat.BalancedTensor.groupBifunctor_map_mk, regularLeftTensorUnitHom_mk]
  change op x.down.unop.unop • g.hom m = g.hom (op x.down.unop.unop • m)
  exact (g.hom.map_smul _ _).symm

end ModuleCat.RegularElement
