/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.FinsuppShift
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The augmented finite-support obstruction and its extension-tower image

The original augmented difference sends `(aₙ,vₙ)` to its scalar head
and the differences for `(a,v) ↦ (a,τ a + shift v)`. Its leading class
maps through the existing triangular extraction to the constant first
basis vector in the shift tower's derived limit. That class is nonzero.
After inclusion in the extension tower it is a literal difference of
the constant scalar-minus-one product element, so its image there is zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open LinearMap.SequentialFinsupp

namespace CategoryTheory.Limits.AugmentedFinsuppShift

universe u

variable {R M N : Type u} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

local instance : EnoughInjectives (ℕᵒᵖ ⥤ ModuleCat.{u} R) :=
  CategoryTheory.InverseTower.enoughInjectives_inverseTower

abbrev State := LinearMap.SequentialTriangular.State (R := R) (V := FinsuppVector M)

def tau (m : M) : R →ₗ[R] FinsuppVector M :=
  (Finsupp.lsingle 0).comp (LinearMap.toSpanSingleton R M m)

@[simp]
theorem tau_one (m : M) : tau (R := R) m 1 = firstBasisVector m := by
  simp [tau, firstBasisVector]

/-- This is the existing augmented operator, with its full scalar head
and all finite-support coefficients retained. -/
abbrev augmentedMorphism (m : M) :=
  LinearMap.SequentialTriangular.previousMorphism (vectorShift (R := R) (M := M)) (tau m)

def leadingY : State (R := R) (M := M) := (1, 0)

def yClass (m : M) : cokernel (augmentedMorphism (R := R) m) :=
  (cokernel.π (augmentedMorphism (R := R) m)).hom leadingY

theorem recoverScalar_leadingY (n : ℕ) :
    LinearMap.SequentialTriangular.recoverScalar (leadingY (R := R) (M := M)) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change LinearMap.SequentialTriangular.recoverScalar leadingY n + 0 = 1
      rw [ih, add_zero]

theorem extractTail_leadingY (m : M) :
    LinearMap.SequentialTriangular.extractTail (tau (R := R) m) leadingY =
      -constantFirstBasisVector m := by
  funext n
  change 0 - tau m (LinearMap.SequentialTriangular.recoverScalar leadingY (n + 1)) =
    -firstBasisVector m
  rw [recoverScalar_leadingY, tau_one, zero_sub]

def originalSchurIso (m : M) :
    cokernel (augmentedMorphism (R := R) m) ≅
      cokernel (LinearMap.SequentialTriangular.reverseDifferenceMorphism
        (vectorShift (R := R) (M := M))) :=
  LinearMap.SequentialTriangular.cokernelIso vectorShift (tau m)

theorem yClass_originalSchur_chart (m : M) :
    (originalSchurIso (R := R) m).hom.hom (yClass (R := R) m) =
      (cokernel.π (LinearMap.SequentialTriangular.reverseDifferenceMorphism
        (vectorShift (R := R) (M := M)))).hom (-constantFirstBasisVector m) := by
  change (cokernel.π (augmentedMorphism m) ≫
    LinearMap.SequentialTriangular.toTailCokernel vectorShift (tau m)).hom leadingY = _
  rw [LinearMap.SequentialTriangular.toTailCokernel_projection,
    ModuleCat.comp_apply, ModuleCat.ofHom_apply, extractTail_leadingY]

def limOneIso (m : M) : cokernel (augmentedMorphism (R := R) m) ≅
    sequentialLimOne (FinsuppShift.shiftTower (R := R) (M := M)) :=
  originalSchurIso m ≪≫ LinearEndomorphismTower.reverseToStandardCokernelIso vectorShift ≪≫
    LinearEndomorphismTower.differenceCokernelIsoLimOne vectorShift

@[reassoc]
theorem limOneIso_projection (m : M) :
    cokernel.π (augmentedMorphism (R := R) m) ≫ (limOneIso m).hom =
      ModuleCat.ofHom (LinearMap.SequentialTriangular.extractTail (tau m)) ≫
        (LinearEndomorphismTower.negativeTupleIso (R := R) (M := FinsuppVector M)).hom ≫
          (LinearEndomorphismTower.productIso vectorShift).hom ≫
            sequentialLimOneπ (FinsuppShift.shiftTower (R := R) (M := M)) := by
  dsimp only [limOneIso, originalSchurIso, Iso.trans_hom,
    LinearMap.SequentialTriangular.cokernelIso]
  simp only [Category.assoc]
  rw [LinearMap.SequentialTriangular.toTailCokernel_projection_assoc,
    LinearEndomorphismTower.reverseToStandardCokernelIso_projection_assoc,
    LinearEndomorphismTower.differenceCokernelIsoLimOne_projection]

def rightDerivedIso (m : M) : cokernel (augmentedMorphism (R := R) m) ≅
    ((lim (J := ℕᵒᵖ) (C := ModuleCat.{u} R)).rightDerived 1).obj
      (FinsuppShift.shiftTower (R := R) (M := M)) :=
  LinearEndomorphismTower.augmentedCokernelIsoRightDerived vectorShift (tau m)

@[reassoc]
theorem rightDerivedIso_projection (m : M) :
    cokernel.π (augmentedMorphism (R := R) m) ≫ (rightDerivedIso m).hom =
      ModuleCat.ofHom (LinearMap.SequentialTriangular.extractTail (tau m)) ≫
        (LinearEndomorphismTower.negativeTupleIso (R := R) (M := FinsuppVector M)).hom ≫
          (LinearEndomorphismTower.productIso vectorShift).hom ≫
            sequentialRightDerivedOneπ (FinsuppShift.shiftTower (R := R) (M := M)) :=
  LinearEndomorphismTower.augmentedCokernelIsoRightDerived_projection vectorShift (tau m)

theorem yClass_limOne_chart (m : M) :
    (limOneIso (R := R) m).hom.hom (yClass (R := R) m) =
      FinsuppShift.limOneBasis (R := R) m := by
  change (cokernel.π (augmentedMorphism m) ≫ (limOneIso m).hom).hom leadingY = _
  rw [limOneIso_projection]
  change (sequentialLimOneπ (FinsuppShift.shiftTower (R := R) (M := M))).hom
    ((LinearEndomorphismTower.productIso vectorShift).hom.hom
      (-(LinearMap.SequentialTriangular.extractTail (tau m) leadingY))) = _
  rw [extractTail_leadingY, neg_neg]
  rfl

theorem yClass_rightDerived_chart (m : M) :
    (rightDerivedIso (R := R) m).hom.hom (yClass (R := R) m) =
      FinsuppShift.rightDerivedBasis (R := R) m := by
  change (cokernel.π (augmentedMorphism m) ≫ (rightDerivedIso m).hom).hom leadingY = _
  rw [rightDerivedIso_projection]
  change (sequentialRightDerivedOneπ (FinsuppShift.shiftTower (R := R) (M := M))).hom
    ((LinearEndomorphismTower.productIso vectorShift).hom.hom
      (-(LinearMap.SequentialTriangular.extractTail (tau m) leadingY))) = _
  rw [extractTail_leadingY, neg_neg]
  rfl

theorem yClass_ne_zero (m : M) (hm : m ≠ 0) : yClass (R := R) m ≠ 0 := by
  intro h
  apply FinsuppShift.rightDerivedBasis_ne_zero m hm
  have hh := congrArg (rightDerivedIso (R := R) m).hom.hom h
  simpa only [yClass_rightDerived_chart, map_zero] using hh

abbrev extensionTower (m : M) : ℕᵒᵖ ⥤ ModuleCat.{u} R :=
  LinearEndomorphismTower.tower (LinearMap.SequentialTriangular.transition vectorShift (tau m))

def tailInclusion : FinsuppVector M →ₗ[R] (R × FinsuppVector M) :=
  (0 : FinsuppVector M →ₗ[R] R).prod (LinearMap.id : FinsuppVector M →ₗ[R] FinsuppVector M)

def tailToExtension (m : M) :
    FinsuppShift.shiftTower (R := R) (M := M) ⟶ extensionTower (R := R) m :=
  LinearEndomorphismTower.towerMap tailInclusion vectorShift
    (LinearMap.SequentialTriangular.transition vectorShift (tau m)) (by
      ext v
      apply Prod.ext
      · rfl
      · change vectorShift v = tau m 0 + vectorShift v
        rw [map_zero, zero_add])

def scalarPreimage (m : M) : sequentialProduct (extensionTower (R := R) m) :=
  (LinearEndomorphismTower.productIso
    (LinearMap.SequentialTriangular.transition vectorShift (tau m))).hom.hom
      (fun _ : ℕ => (-1, 0))

/-- The actual extension-tower product difference has this constant
scalar product element as a preimage of the included nonzero tail class. -/
theorem tailToExtension_basis_is_difference (m : M) :
    (sequentialProductMap (tailToExtension (R := R) m)).hom
      (FinsuppShift.basisProduct (R := R) m) =
        (sequentialDifference (extensionTower (R := R) m)).hom (scalarPreimage m) := by
  have hw : (-LinearMap.SequentialTriangular.reverseDifference
      (LinearMap.SequentialTriangular.transition vectorShift (tau (R := R) m)))
        (fun _ : ℕ => (-1, 0)) =
      LinearMap.SequentialTriangular.tailMap tailInclusion (constantFirstBasisVector m) := by
    funext n
    apply Prod.ext
    · change -((-1 : R) - (-1)) = 0
      simp
    · change -(tau m (-1) + vectorShift (R := R) (0 : FinsuppVector M) - 0) = firstBasisVector m
      rw [map_zero, add_zero, sub_zero, map_neg, tau_one, neg_neg]
  change ((LinearEndomorphismTower.productIso (vectorShift (R := R) (M := M))).hom ≫
    sequentialProductMap (tailToExtension m)).hom (constantFirstBasisVector m) =
      ((LinearEndomorphismTower.productIso
        (LinearMap.SequentialTriangular.transition vectorShift (tau m))).hom ≫
          sequentialDifference (extensionTower m)).hom (fun _ : ℕ => (-1, 0))
  rw [← LinearEndomorphismTower.tupleMap_productIso,
    ← LinearEndomorphismTower.difference_native_square]
  simp only [ModuleCat.comp_apply, ModuleCat.ofHom_apply, hw]

theorem limOneBasis_extension_zero (m : M) :
    (sequentialLimOneMap (tailToExtension (R := R) m)).hom
      (FinsuppShift.limOneBasis (R := R) m) = 0 := by
  change (sequentialLimOneπ (FinsuppShift.shiftTower (R := R) (M := M)) ≫
    sequentialLimOneMap (tailToExtension m)).hom (FinsuppShift.basisProduct (R := R) m) = 0
  rw [sequentialLimOneπ_comp_map, ModuleCat.comp_apply, tailToExtension_basis_is_difference,
    ← ModuleCat.comp_apply, sequentialDifference_comp_limOneπ]
  rfl

theorem rightDerivedBasis_extension_zero (m : M) :
    (((lim (J := ℕᵒᵖ) (C := ModuleCat.{u} R)).rightDerived 1).map
      (tailToExtension (R := R) m)).hom (FinsuppShift.rightDerivedBasis (R := R) m) = 0 := by
  change (sequentialRightDerivedOneπ (FinsuppShift.shiftTower (R := R) (M := M)) ≫
    ((lim (J := ℕᵒᵖ) (C := ModuleCat.{u} R)).rightDerived 1).map
      (tailToExtension m)).hom (FinsuppShift.basisProduct (R := R) m) = 0
  rw [← sequentialRightDerivedOneπ_naturality, ModuleCat.comp_apply,
    tailToExtension_basis_is_difference, ← ModuleCat.comp_apply,
    sequentialDifference_rightDerivedOneπ_zero]
  rfl

theorem yClass_extension_limOne_zero (m : M) :
    (sequentialLimOneMap (tailToExtension (R := R) m)).hom
      ((limOneIso (R := R) m).hom.hom (yClass (R := R) m)) = 0 := by
  rw [yClass_limOne_chart]
  exact limOneBasis_extension_zero m

theorem yClass_extension_rightDerived_zero (m : M) :
    (((lim (J := ℕᵒᵖ) (C := ModuleCat.{u} R)).rightDerived 1).map
      (tailToExtension (R := R) m)).hom
        ((rightDerivedIso (R := R) m).hom.hom (yClass (R := R) m)) = 0 := by
  rw [yClass_rightDerived_chart]
  exact rightDerivedBasis_extension_zero m

theorem tau_coefficientMap (e : M →ₗ[R] N) (m : M) :
    (coefficientMap e).comp (tau (R := R) m) = tau (R := R) (e m) := by
  ext a j
  cases j with
  | zero => simp [tau, map_smul]
  | succ j => simp [tau]

def augmentedCoefficientMap (e : M →ₗ[R] N) (m : M) :
    cokernel (augmentedMorphism (R := R) m) ⟶ cokernel (augmentedMorphism (R := R) (e m)) :=
  LinearMap.SequentialTriangular.previousCokernelMap (coefficientMap e)
    vectorShift vectorShift (tau m) (tau (e m))
      (coefficientMap_vectorShift e) (tau_coefficientMap e m)

@[reassoc]
theorem originalSchurIso_coefficient_naturality (e : M →ₗ[R] N) (m : M) :
    augmentedCoefficientMap e m ≫ (originalSchurIso (R := R) (e m)).hom =
      (originalSchurIso (R := R) m).hom ≫
        LinearMap.SequentialTriangular.tailCokernelMap (coefficientMap e)
          vectorShift vectorShift (coefficientMap_vectorShift e) :=
  LinearMap.SequentialTriangular.cokernelIso_naturality (coefficientMap e)
    vectorShift vectorShift (tau m) (tau (e m))
      (coefficientMap_vectorShift e) (tau_coefficientMap e m)

theorem augmentedCoefficientMap_yClass (e : M →ₗ[R] N) (m : M) :
    (augmentedCoefficientMap e m).hom (yClass (R := R) m) = yClass (R := R) (e m) := by
  change (cokernel.π (augmentedMorphism m) ≫ augmentedCoefficientMap e m).hom leadingY = _
  simp only [augmentedCoefficientMap, LinearMap.SequentialTriangular.previousCokernelMap,
    cokernel.map, cokernel.π_desc]
  have hy : LinearMap.SequentialTriangular.stateMap (coefficientMap e)
      (leadingY (R := R) (M := M)) = leadingY (R := R) (M := N) := by
    apply Prod.ext
    · rfl
    · funext n
      apply Prod.ext
      · rfl
      · exact map_zero _
  rw [ModuleCat.comp_apply, ModuleCat.ofHom_apply, hy]
  rfl

theorem f2_tau_eq_lsingle : tau (R := ZMod 2) (1 : ZMod 2) = Finsupp.lsingle 0 := by
  ext a
  simp [tau]

/-- In characteristic two the original raw extraction itself gives the
positive constant first-basis-vector sequence. -/
theorem f2_yClass_originalSchur_chart :
    (originalSchurIso (R := ZMod 2) (1 : ZMod 2)).hom.hom
      (yClass (R := ZMod 2) (1 : ZMod 2)) =
        (cokernel.π (LinearMap.SequentialTriangular.reverseDifferenceMorphism
          (vectorShift (R := ZMod 2) (M := ZMod 2)))).hom
            (constantFirstBasisVector (1 : ZMod 2)) := by
  rw [yClass_originalSchur_chart]
  have h : -(1 : ZMod 2) = 1 := by decide
  have hv : -constantFirstBasisVector (1 : ZMod 2) =
      constantFirstBasisVector (1 : ZMod 2) := by
    funext n
    ext j
    by_cases hj : j = 0
    · subst j
      simpa [constantFirstBasisVector, firstBasisVector] using h
    · simp [constantFirstBasisVector, firstBasisVector, hj, Ne.symm hj]
  rw [hv]

theorem f2_yClass_ne_zero : yClass (R := ZMod 2) (1 : ZMod 2) ≠ 0 :=
  yClass_ne_zero (R := ZMod 2) _ (by decide)

theorem f2_rawTailClass_ne_zero :
    (cokernel.π (LinearMap.SequentialTriangular.reverseDifferenceMorphism
      (vectorShift (R := ZMod 2) (M := ZMod 2)))).hom
        (constantFirstBasisVector (1 : ZMod 2)) ≠ 0 := by
  intro h
  apply f2_yClass_ne_zero
  have hh := congrArg (originalSchurIso (R := ZMod 2) (1 : ZMod 2)).inv.hom h
  simpa only [← f2_yClass_originalSchur_chart, ModuleCat.inv_hom_apply, map_zero] using hh

theorem f2_scalarPreimage_chart : scalarPreimage (R := ZMod 2) (1 : ZMod 2) =
    (LinearEndomorphismTower.productIso (LinearMap.SequentialTriangular.transition
      (vectorShift (R := ZMod 2) (M := ZMod 2)) (tau (1 : ZMod 2)))).hom.hom
        (fun _ : ℕ => ((1 : ZMod 2), 0)) := by
  dsimp only [scalarPreimage]
  congr 1
  funext n
  exact Prod.ext (by decide) rfl

end CategoryTheory.Limits.AugmentedFinsuppShift
