/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.BifunctorColimits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Exact coefficient colimits with torsion integer modules

Tensor over `ℤ` with the projective unit module. The coefficient diagram has two legs,
multiplication by `2` and by `3`, into `ZMod 6`. Its index has a terminal object and is
filtered. The coefficient complex contains the nonzero tensor `1 ⊗ 2`; the two legs
send its coefficient to `4` and `0`. The all-degree derived colimit API is instantiated
without flatness of the coefficient module, and its injection/naturality laws are used.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace BifunctorCoefficientColimitIntegerTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev B := ModuleCat.of ℤ (ZMod 6)
private abbrev J := WalkingCospan
private abbrev F : C ⥤ C ⥤ C := curriedTensor C
private abbrev P : ChainComplex C ℕ := (ChainComplex.single₀ C).obj Z

private def terminalOne : IsTerminal WalkingCospan.one :=
  IsTerminal.ofUniqueHom
    (fun j => match j with
      | WalkingCospan.left => WalkingCospan.Hom.inl
      | WalkingCospan.right => WalkingCospan.Hom.inr
      | WalkingCospan.one => 𝟙 _)
    (by
      intro j f
      cases j with
      | none => cases f; rfl
      | some j => cases j <;> cases f <;> rfl)

private instance : IsFiltered J := IsFiltered.of_isTerminal J terminalOne

private instance : (colim (J := J) (C := C)).PreservesHomology := by
  let _ : HasBinaryBiproducts (J ⥤ C) := HasBinaryBiproducts.of_hasBinaryProducts
  let _ : (colim (J := J) (C := C)).Additive :=
    preservesFiniteColimits_le_additiveFunctor (J ⥤ C) C _ (by infer_instance)
  exact Functor.preservesHomology_of_preservesEpis_and_kernels (colim (J := J) (C := C))

private abbrev K : J ⥤ C := cospan ((2 : ℤ) • 𝟙 B) ((3 : ℤ) • 𝟙 B)
private def tensorTwo : ((F.coefficientComplexFunctor P).obj B).X 0 :=
  (1 : ℤ) ⊗ₜ[ℤ] (2 : ZMod 6)

example : tensorTwo ≠ 0 := by
  intro h
  have hValue := congrArg (TensorProduct.lid ℤ (ZMod 6)) h
  change (2 : ZMod 6) = 0 at hValue
  exact (by decide : (2 : ZMod 6) ≠ 0) hValue

example : (K.map WalkingCospan.Hom.inl).hom (2 : ZMod 6) = (4 : ZMod 6) := by
  change (2 : ℤ) • (2 : ZMod 6) = 4
  decide

example : (K.map WalkingCospan.Hom.inr).hom (2 : ZMod 6) = 0 := by
  change (3 : ℤ) • (2 : ZMod 6) = 0
  decide

example :
    (((F.coefficientComplexFunctor P).map (K.map WalkingCospan.Hom.inl)).f 0).hom tensorTwo =
      (1 : ℤ) ⊗ₜ[ℤ] (4 : ZMod 6) := by
  rw [F.coefficientComplexFunctor_map_f]
  change (TensorProduct.map (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
      (((2 : ℤ) • 𝟙 B).hom)) ((1 : ℤ) ⊗ₜ[ℤ] (2 : ZMod 6)) = _
  rw [TensorProduct.map_tmul]
  rfl

example :
    (F.coefficientComplexFunctor P).map (colimit.ι K WalkingCospan.left) ≫
        (F.coefficientComplexColimitIso J P K).hom =
      colimit.ι (K ⋙ F.coefficientComplexFunctor P) WalkingCospan.left :=
  F.map_ι_coefficientComplexColimitIso_hom J P K WalkingCospan.left

example (n : ℕ) : PreservesColimitsOfShape J ((F.leftDerivedBifunctor n).obj Z) :=
  F.leftDerivedBifunctor_obj_preservesColimitsOfShape_of_projective J Z n
    (fun _ _ => inferInstance)

example :
    ((F.leftDerivedBifunctor 0).obj Z).map (colimit.ι K WalkingCospan.left) ≫
        (F.leftDerivedBifunctorCoefficientColimitIso (hF := fun X _ => inferInstance) J Z 0 K).hom =
      colimit.ι (K ⋙ (F.leftDerivedBifunctor 0).obj Z) WalkingCospan.left :=
  F.map_ι_leftDerivedBifunctorCoefficientColimitIso_hom
    (hF := fun X _ => inferInstance) J Z 0 K WalkingCospan.left

private def scalarAt (k : ℤ) (j : J) : K.obj j ⟶ K.obj j := by
  cases j with
  | none => exact k • 𝟙 B
  | some j => cases j <;> exact k • 𝟙 B

private def doubling : K ⟶ K where
  app j := scalarAt 2 j
  naturality {_ _} f := by
    cases f with
    | id =>
      rename_i i
      have hi : K.map (WidePullbackShape.Hom.id i) = 𝟙 (K.obj i) := K.map_id i
      calc
        _ = scalarAt 2 i := by
          rw [hi] <;> exact Category.id_comp _
        _ = _ := by
          rw [hi] <;> exact (Category.comp_id _).symm
    | term j =>
      cases j <;> simp [K, scalarAt, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        smul_smul, mul_comm]

example :
    ((F.leftDerivedBifunctor 0).obj Z).map (colimMap doubling) ≫
        (F.leftDerivedBifunctorCoefficientColimitIso (hF := fun X _ => inferInstance) J Z 0 K).hom =
      (F.leftDerivedBifunctorCoefficientColimitIso (hF := fun X _ => inferInstance) J Z 0 K).hom ≫
        colimMap (Functor.whiskerRight doubling ((F.leftDerivedBifunctor 0).obj Z)) :=
  F.leftDerivedBifunctorCoefficientColimitIso_hom_naturality
    (hF := fun X _ => inferInstance) J Z 0 doubling

example :
    ((F.leftDerivedBifunctor 0).map ((3 : ℤ) • 𝟙 Z)).app (colimit K) ≫
        (F.leftDerivedBifunctorCoefficientColimitIso (hF := fun X _ => inferInstance) J Z 0 K).hom =
      (F.leftDerivedBifunctorCoefficientColimitIso (hF := fun X _ => inferInstance) J Z 0 K).hom ≫
        colimMap (Functor.whiskerLeft K ((F.leftDerivedBifunctor 0).map ((3 : ℤ) • 𝟙 Z))) :=
  F.leftDerivedBifunctorCoefficientColimitIso_hom_naturality_left
    (hF := fun X _ => inferInstance) J ((3 : ℤ) • 𝟙 Z) 0 K

end BifunctorCoefficientColimitIntegerTests
