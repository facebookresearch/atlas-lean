/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExt
public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroupAdjunction

/-!
# The regular right factor in the existing balanced tensor functor

The canonical regular right carrier is Main's `ULift Rᵐᵒᵖ`. Tensoring this
factor with a left coefficient module recovers its additive group. The
comparison comes from the existing tensor–Hom adjunction and evaluation
at the original ring unit. It is natural in the coefficient module and
carries the actual left-multiplication presentation arrow to the scalar
action on that module. The ring and carrier heights remain independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]

abbrev rightTensorGroup (N : ModuleCat.{max u v} R) :
    ModuleCat.{max u v} Rᵐᵒᵖ ⥤ AddCommGrpCat.{max u v} :=
  (ModuleCat.BalancedTensor.groupBifunctor R).flip.obj N

instance rightTensorGroup_additive (N : ModuleCat.{max u v} R) :
    (rightTensorGroup R N).Additive where
  map_add {_M _M'} f g :=
    NatTrans.congr_app ((ModuleCat.BalancedTensor.groupBifunctor R).map_add (f := f) (g := g)) N

abbrev coefficientGroup (N : ModuleCat.{max u v} R) : AddCommGrpCat.{max u v} :=
  (forget₂ (ModuleCat.{max u v} R) AddCommGrpCat.{max u v}).obj N

variable (N : ModuleCat.{max u v} R)

/-- Evaluation at the unit, uncurried by the existing group tensor–Hom adjunction. -/
def regularTensorUnitHom :
    (rightTensorGroup R N).obj (rightRegular.{u, v} R) ⟶ coefficientGroup R N :=
  ModuleCat.BalancedTensor.groupUncurry R (rightRegular.{u, v} R) N (coefficientGroup R N)
    (regularHomFrom.{u, v} R
      (ModuleCat.BalancedTensor.groupHomObj R N (coefficientGroup R N))
      (𝟙 (coefficientGroup R N))).hom

theorem regularTensorUnitHom_mk (x : rightRegular.{u, v} R) (n : N) :
    letI : Module ℤ N := Module.compHom N (algebraMap ℤ R)
    (regularTensorUnitHom R N).hom
      (TensorProduct.Balanced.mk ℤ R (rightRegular.{u, v} R) N x n) = x.down.unop • n := by
  letI : Module ℤ N := Module.compHom N (algebraMap ℤ R)
  change ((regularHomFrom.{u, v} R
    (ModuleCat.BalancedTensor.groupHomObj R N (coefficientGroup R N))
    (𝟙 (coefficientGroup R N))).hom x).hom n = x.down.unop • n
  let g : ModuleCat.BalancedTensor.groupHomObj R N (coefficientGroup R N) :=
    𝟙 (coefficientGroup R N)
  change ((regularHomFrom R
    (ModuleCat.BalancedTensor.groupHomObj R N (coefficientGroup R N)) g).hom x).hom n = _
  calc
    _ = (x.down • g).hom n := by
      exact congrArg
        (fun f : ModuleCat.BalancedTensor.groupHomObj R N (coefficientGroup R N) =>
          f.hom n)
        (regularHomFrom_apply R
          (ModuleCat.BalancedTensor.groupHomObj R N (coefficientGroup R N))
          g x)
    _ = _ := by
      simpa only [g, AddCommGrpCat.id_apply] using
        (ChainComplex.homGroupModule_smul_apply R N (coefficientGroup R N)
          x.down g n)

/-- Insert the original ring unit in the regular right factor. -/
def regularTensorUnitInv :
    coefficientGroup R N ⟶ (rightTensorGroup R N).obj (rightRegular.{u, v} R) :=
  letI : Module ℤ N := Module.compHom N (algebraMap ℤ R)
  AddCommGrpCat.ofHom
    ((TensorProduct.Balanced.mk ℤ R (rightRegular.{u, v} R) N
      (ULift.up (1 : Rᵐᵒᵖ))).toAddMonoidHom)

theorem regularTensorUnitInv_apply (n : N) :
    letI : Module ℤ N := Module.compHom N (algebraMap ℤ R)
    (regularTensorUnitInv R N).hom n =
      TensorProduct.Balanced.mk ℤ R (rightRegular.{u, v} R) N (ULift.up 1) n := rfl

theorem regularTensorUnitInv_hom : regularTensorUnitInv R N ≫ regularTensorUnitHom R N =
    𝟙 (coefficientGroup R N) := by
  letI : Module ℤ N := Module.compHom N (algebraMap ℤ R)
  ext n
  change (regularTensorUnitHom R N).hom
    (TensorProduct.Balanced.mk ℤ R (rightRegular.{u, v} R) N (ULift.up 1) n) = n
  rw [regularTensorUnitHom_mk]
  let n' : N := n
  change (1 : R) • n' = n'
  exact one_smul R n'

theorem regularTensorUnitHom_inv : regularTensorUnitHom R N ≫ regularTensorUnitInv R N =
    𝟙 ((rightTensorGroup R N).obj (rightRegular.{u, v} R)) := by
  letI : Module ℤ N := Module.compHom N (algebraMap ℤ R)
  apply ModuleCat.BalancedTensor.groupHom_ext R (rightRegular.{u, v} R) N _
  intro x n
  change (regularTensorUnitInv R N).hom
    ((regularTensorUnitHom R N).hom
      (TensorProduct.Balanced.mk ℤ R (rightRegular.{u, v} R) N x n)) =
        TensorProduct.Balanced.mk ℤ R (rightRegular.{u, v} R) N x n
  rw [regularTensorUnitHom_mk, regularTensorUnitInv_apply]
  have hx : op x.down.unop • (ULift.up 1 : rightRegular.{u, v} R) = x := by
    apply ULift.ext
    change op x.down.unop * (1 : Rᵐᵒᵖ) = x.down
    simp only [op_unop, mul_one]
  change TensorProduct.Balanced.mk ℤ R (rightRegular.{u, v} R) N
    (ULift.up 1) (x.down.unop • n) =
      TensorProduct.Balanced.mk ℤ R (rightRegular.{u, v} R) N x n
  simpa only [hx] using
    (TensorProduct.Balanced.balance ℤ R (rightRegular.{u, v} R) N x.down.unop (ULift.up 1) n).symm

/-- The actual balanced regular-factor comparison, with both inverse identities proved. -/
def regularRightTensorUnitIso :
    (rightTensorGroup R N).obj (rightRegular.{u, v} R) ≅ coefficientGroup R N where
  hom := regularTensorUnitHom R N
  inv := regularTensorUnitInv R N
  hom_inv_id := regularTensorUnitHom_inv R N
  inv_hom_id := regularTensorUnitInv_hom R N

@[reassoc]
theorem regularRightTensorUnitIso_leftMultiplication (a : R) :
    (rightTensorGroup R N).map (leftMultiplication.{u, v} R a) ≫
        (regularRightTensorUnitIso R N).hom =
      (regularRightTensorUnitIso R N).hom ≫ AddCommGrpCat.ofHom (coefficientAction R a N) := by
  letI : Module ℤ N := Module.compHom N (algebraMap ℤ R)
  apply ModuleCat.BalancedTensor.groupHom_ext R (rightRegular.{u, v} R) N _
  intro x n
  simp only [AddCommGrpCat.comp_apply, regularRightTensorUnitIso,
    ModuleCat.BalancedTensor.groupBifunctor_map_mk, regularTensorUnitHom_mk,
    leftMultiplication_unop_apply]
  change (a * x.down.unop) • n = a • (x.down.unop • n)
  exact mul_smul _ _ _

@[reassoc]
theorem regularRightTensorUnitIso_coefficient {N' : ModuleCat.{max u v} R} (g : N ⟶ N') :
    ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g).app (rightRegular.{u, v} R) ≫
        (regularRightTensorUnitIso R N').hom =
      (regularRightTensorUnitIso R N).hom ≫
        (forget₂ (ModuleCat.{max u v} R) AddCommGrpCat.{max u v}).map g := by
  letI : Module ℤ N := Module.compHom N (algebraMap ℤ R)
  letI : Module ℤ N' := Module.compHom N' (algebraMap ℤ R)
  apply ModuleCat.BalancedTensor.groupHom_ext R (rightRegular.{u, v} R) N _
  intro x n
  simp only [AddCommGrpCat.comp_apply, regularRightTensorUnitIso,
    ModuleCat.BalancedTensor.groupBifunctor_obj_map_mk, regularTensorUnitHom_mk]
  change x.down.unop • g.hom n = g.hom (x.down.unop • n)
  exact (g.hom.map_smul _ _).symm

end ModuleCat.RegularElement
