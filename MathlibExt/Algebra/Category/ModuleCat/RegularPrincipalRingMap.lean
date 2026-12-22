/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementTor
public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.Along
public import Mathlib.Algebra.Algebra.Hom

/-!
# The actual scalar-changing map of regular tensor presentations

An arbitrary ring map carries the regular right carrier by its native
restriction-linear map. Main's balanced `mapAlong` applies this actual map
to the degree-zero and degree-one tensor terms. Both unit readers give the
same original coefficient element, so these term maps are isomorphisms.
The maps commute with the actual scalar presentation differentials.

The original rings and coefficient carrier remain independent. No
flatness or projectivity preservation by restriction is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement

universe uR uS v

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S] (f : R →+* S)

abbrev ringMapRegularR : ModuleCat.{max uR uS v} Rᵐᵒᵖ :=
  rightRegular.{uR, max uR uS v} R
abbrev ringMapRegularS : ModuleCat.{max uR uS v} Sᵐᵒᵖ :=
  rightRegular.{uS, max uR uS v} S

/-- The actual restriction-linear map on the two canonical regular right carriers. -/
def regularRingHom : ringMapRegularR.{uR, uS, v} (R := R) ⟶
    (ModuleCat.restrictScalars f.op).obj (ringMapRegularS.{uR, uS, v} (S := S)) := by
  letI : Module Rᵐᵒᵖ (ringMapRegularS.{uR, uS, v} (S := S)) :=
    ((ModuleCat.restrictScalars f.op).obj
      (ringMapRegularS.{uR, uS, v} (S := S))).isModule
  exact ModuleCat.ofHom (R := Rᵐᵒᵖ)
    (X := ringMapRegularR.{uR, uS, v} (R := R))
    (Y := (ModuleCat.restrictScalars f.op).obj
      (ringMapRegularS.{uR, uS, v} (S := S)))
    { toFun := fun x => ULift.up (f.op x.down)
      map_add' := fun x y => by
        apply ULift.ext
        exact f.op.map_add _ _
      map_smul' := fun r x => by
        apply ULift.ext
        change f.op (r * x.down) = f.op r * f.op x.down
        exact f.op.map_mul _ _ }

abbrev regularGroundMap :
    ringMapRegularR.{uR, uS, v} (R := R) →ₗ[ℤ] ringMapRegularS.{uR, uS, v} (S := S) :=
  (regularRingHom f).hom.toAddMonoidHom.toIntLinearMap

theorem regularGroundMap_unop (x : ringMapRegularR.{uR, uS, v} (R := R)) :
    (regularGroundMap f x).down.unop = f x.down.unop := by
  change (f.op x.down).unop = f x.down.unop
  rfl

theorem regularGroundMap_semilinear (r : R) (x : ringMapRegularR.{uR, uS, v} (R := R)) :
    regularGroundMap f (op r • x) = op (f.toIntAlgHom r) • regularGroundMap f x := by
  apply ULift.ext
  change f.op (op r * x.down) = op (f r) * f.op x.down
  exact f.op.map_mul _ _

variable (N : ModuleCat.{max uR uS v} S)

abbrev ringMapRestrictedCoefficient : ModuleCat.{max uR uS v} R :=
  (ModuleCat.restrictScalars f).obj N

/-- Main's actual balanced scalar-changing component, with its integer ground map retained. -/
def regularTensorRingMap :
    (rightTensorGroup.{uR, max uR uS v} R (ringMapRestrictedCoefficient f N)).obj
        (ringMapRegularR.{uR, uS, v} (R := R)) ⟶
      (rightTensorGroup.{uS, max uR uS v} S N).obj (ringMapRegularS.{uR, uS, v} (S := S)) :=
  (forget₂ (ModuleCat.{max uR uS v} ℤ) AddCommGrpCat.{max uR uS v}).map
    (ModuleCat.BalancedTensor.Along.component ℤ f.toIntAlgHom (regularGroundMap f)
      (regularGroundMap_semilinear f) N)

theorem regularTensorRingMap_mk (x : ringMapRegularR.{uR, uS, v} (R := R)) (n : N) :
    (regularTensorRingMap f N).hom
        (ModuleCat.BalancedTensor.Along.sourceMk ℤ f.toIntAlgHom N x n) =
      ModuleCat.BalancedTensor.Along.targetMk ℤ N (regularGroundMap f x) n :=
  ModuleCat.BalancedTensor.Along.component_mk ℤ f.toIntAlgHom (regularGroundMap f)
    (regularGroundMap_semilinear f) N x n

/-- The two actual regular tensor maps read the same original coefficient. -/
@[reassoc]
theorem regularTensorRingMap_unit :
    regularTensorRingMap f N ≫ (regularRightTensorUnitIso.{uS, max uR uS v} S N).hom =
      (regularRightTensorUnitIso.{uR, max uR uS v} R
        (ringMapRestrictedCoefficient f N)).hom := by
  let NR := ringMapRestrictedCoefficient f N
  letI : Module ℤ NR := Module.compHom NR (algebraMap ℤ R)
  let uS : (rightTensorGroup.{uS, max uR uS v} S N).obj
      (ringMapRegularS.{uR, uS, v} (S := S)) →+ N :=
    (regularRightTensorUnitIso.{uS, max uR uS v} S N).hom.hom
  let uR : (rightTensorGroup.{uR, max uR uS v} R NR).obj
      (ringMapRegularR.{uR, uS, v} (R := R)) →+ N :=
    (regularRightTensorUnitIso.{uR, max uR uS v} R NR).hom.hom
  apply ModuleCat.BalancedTensor.groupHom_ext R (ringMapRegularR.{uR, uS, v} (R := R)) NR _
  intro x n
  change uS
      ((regularTensorRingMap f N).hom
        (ModuleCat.BalancedTensor.Along.sourceMk ℤ f.toIntAlgHom N x n)) =
    uR (ModuleCat.BalancedTensor.Along.sourceMk ℤ f.toIntAlgHom N x n)
  have hS : uS
      (ModuleCat.BalancedTensor.Along.targetMk ℤ N (regularGroundMap f x) n) =
      (regularGroundMap f x).down.unop • (n : N) := by
    have hs := regularTensorUnitHom_mk.{uS, max uR uS v} S N (regularGroundMap f x) n
    have hsN := congrArg (fun y : coefficientGroup.{uS, max uR uS v} S N =>
      (show N from y)) hs
    change uS
      (ModuleCat.BalancedTensor.Along.targetMk ℤ N (regularGroundMap f x) n) =
      (regularGroundMap f x).down.unop • (n : N) at hsN
    exact hsN
  have hR : uR (ModuleCat.BalancedTensor.Along.sourceMk ℤ f.toIntAlgHom N x n) =
      (show N from x.down.unop • (n : NR)) := by
    have hr := regularTensorUnitHom_mk.{uR, max uR uS v} R NR x n
    have hrN := congrArg (fun y : coefficientGroup.{uR, max uR uS v} R NR =>
      (show N from y)) hr
    change uR (ModuleCat.BalancedTensor.Along.sourceMk ℤ f.toIntAlgHom N x n) =
      (show N from x.down.unop • (n : NR)) at hrN
    exact hrN
  have hmk : uS
      ((regularTensorRingMap f N).hom
        (ModuleCat.BalancedTensor.Along.sourceMk ℤ f.toIntAlgHom N x n)) =
      uS (ModuleCat.BalancedTensor.Along.targetMk ℤ N (regularGroundMap f x) n) :=
    congrArg (fun t => uS t) (regularTensorRingMap_mk.{uR, uS, v} f N x (n : N))
  have hground : (regularGroundMap f x).down.unop • (n : N) =
      f x.down.unop • (n : N) :=
    congrArg (fun s : S => s • (n : N)) (regularGroundMap_unop f x)
  have hrestricted : f x.down.unop • (n : N) =
      (show N from x.down.unop • (n : NR)) := rfl
  exact hmk.trans (hS.trans (hground.trans (hrestricted.trans hR.symm)))

theorem regularTensorRingMap_eq_units : regularTensorRingMap f N =
    (regularRightTensorUnitIso.{uR, max uR uS v} R
      (ringMapRestrictedCoefficient f N)).hom ≫
        (regularRightTensorUnitIso.{uS, max uR uS v} S N).inv := by
  let A := coefficientGroup.{uS, max uR uS v} S N
  let eR : (rightTensorGroup.{uR, max uR uS v} R
      (ringMapRestrictedCoefficient f N)).obj (ringMapRegularR.{uR, uS, v} (R := R)) ≅ A :=
    regularRightTensorUnitIso.{uR, max uR uS v} R (ringMapRestrictedCoefficient f N)
  let eS : (rightTensorGroup.{uS, max uR uS v} S N).obj
      (ringMapRegularS.{uR, uS, v} (S := S)) ≅ A :=
    regularRightTensorUnitIso.{uS, max uR uS v} S N
  change regularTensorRingMap f N = eR.hom ≫ eS.inv
  apply (cancel_mono eS.hom).1
  calc
    _ = eR.hom := regularTensorRingMap_unit f N
    _ = eR.hom ≫ 𝟙 A := (Category.comp_id _).symm
    _ = eR.hom ≫ (eS.inv ≫ eS.hom) :=
      congrArg (fun k : A ⟶ A => eR.hom ≫ k) eS.inv_hom_id.symm
    _ = _ := (Category.assoc _ _ _).symm

instance regularTensorRingMap_isIso : IsIso (regularTensorRingMap f N) := by
  rw [regularTensorRingMap_eq_units]
  change IsIso (((regularRightTensorUnitIso.{uR, max uR uS v} R
    (ringMapRestrictedCoefficient f N)) ≪≫
      (regularRightTensorUnitIso.{uS, max uR uS v} S N).symm).hom)
  infer_instance

theorem coefficientAction_restrictScalars (a : R) :
    coefficientAction R a (ringMapRestrictedCoefficient f N) = coefficientAction S (f a) N := by
  apply AddMonoidHom.ext
  intro n
  rfl

/-- The same real term map commutes with both regular-scalar tensor differentials. -/
@[reassoc]
theorem regularTensorRingMap_differential (a : R) :
    (rightTensorGroup.{uR, max uR uS v} R (ringMapRestrictedCoefficient f N)).map
        (leftMultiplication.{uR, max uR uS v} R a) ≫ regularTensorRingMap f N =
      regularTensorRingMap f N ≫ (rightTensorGroup.{uS, max uR uS v} S N).map
        (leftMultiplication.{uS, max uR uS v} S (f a)) := by
  apply (cancel_mono (regularRightTensorUnitIso.{uS, max uR uS v} S N).hom).1
  let NR := ringMapRestrictedCoefficient f N
  let A := coefficientGroup.{uS, max uR uS v} S N
  let uS : (rightTensorGroup.{uS, max uR uS v} S N).obj
      (ringMapRegularS.{uR, uS, v} (S := S)) →+ N :=
    (regularRightTensorUnitIso.{uS, max uR uS v} S N).hom.hom
  let uR : (rightTensorGroup.{uR, max uR uS v} R NR).obj
      (ringMapRegularR.{uR, uS, v} (R := R)) →+ N :=
    (regularRightTensorUnitIso.{uR, max uR uS v} R NR).hom.hom
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change uS ((regularTensorRingMap f N).hom
      (((rightTensorGroup.{uR, max uR uS v} R NR).map
        (leftMultiplication.{uR, max uR uS v} R a)).hom x)) =
    uS (((rightTensorGroup.{uS, max uR uS v} S N).map
      (leftMultiplication.{uS, max uR uS v} S (f a))).hom
      ((regularTensorRingMap f N).hom x))
  have hunit (t : (rightTensorGroup.{uR, max uR uS v} R NR).obj
      (ringMapRegularR.{uR, uS, v} (R := R))) :
      uS ((regularTensorRingMap f N).hom t) = uR t :=
    congrArg (fun k : (rightTensorGroup.{uR, max uR uS v} R NR).obj
      (ringMapRegularR.{uR, uS, v} (R := R)) ⟶ A => (show N from k t))
      (regularTensorRingMap_unit f N)
  have hr := ConcreteCategory.congr_hom
    (regularRightTensorUnitIso_leftMultiplication.{uR, max uR uS v} R NR a) x
  have hrN := congrArg (fun y : coefficientGroup.{uR, max uR uS v} R NR =>
    (show N from y)) hr
  change uR (((rightTensorGroup.{uR, max uR uS v} R NR).map
      (leftMultiplication.{uR, max uR uS v} R a)).hom x) =
    coefficientAction R a NR (uR x) at hrN
  have hs := ConcreteCategory.congr_hom
    (regularRightTensorUnitIso_leftMultiplication.{uS, max uR uS v} S N (f a))
    ((regularTensorRingMap f N).hom x)
  have hsN := congrArg (fun y : coefficientGroup.{uS, max uR uS v} S N =>
    (show N from y)) hs
  change uS (((rightTensorGroup.{uS, max uR uS v} S N).map
      (leftMultiplication.{uS, max uR uS v} S (f a))).hom
      ((regularTensorRingMap f N).hom x)) =
    coefficientAction S (f a) N (uS ((regularTensorRingMap f N).hom x)) at hsN
  exact (hunit _).trans (hrN.trans
    ((congrArg (fun k : N →+ N => k (uR x)) (coefficientAction_restrictScalars f N a)).trans
      ((congrArg (coefficientAction S (f a) N) (hunit x).symm).trans hsN.symm)))

end ModuleCat.RegularElement
