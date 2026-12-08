/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.DerivedTensor.UnboundedScalar.ZeroDifferentialModels
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
meta import Lean.Elab.Tactic.Omega

/-!
# Nonflat integral readouts of genuinely unbounded K-projective scalar transport

The source has a free copy of ℤ in every integer degree and zero differential. It is
genuinely K-projective by independent projective lifts and has neither an upper nor a
lower support bound. Scalar extension along ℤ→ℤ/2ℤ remains K-projective by exact restriction.

An actual adjunction readout sends the extended unit tensor to 1 modulo 2. The native
zero-differential homology coordinates therefore give a nonzero class in every integer
degree, and prove that the extended complex is also unbounded in both directions.
The actual input endomorphism ×2 induces the zero scalar model map and kills those
nonzero classes. With an actual source-model family supplied, the full-derived factory
computes this same unbounded model and zero input map. No global existence assertion,
scalar-flatness hypothesis, supplied output isomorphism or nonzero-class premise is used.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open ModuleCat.DerivedTensor.UnboundedScalar

namespace MathlibExtTest.DerivedTensor.UnboundedKProjectiveScalarIntegral

private abbrev S := ZMod 2
private abbrev A : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
private abbrev B : ModuleCat.{0} S := ModuleCat.of S S
private abbrev f : ℤ →+* S := Int.castRingHom S
private abbrev F := ModuleCat.DerivedTensor.BaseChange.extendModules.{0, 0, 0} f

local instance : F.Additive := ModuleCat.DerivedTensor.BaseChange.extendModules_additive f

private def source : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.zeroDifferentialComplex (fun _ => A)

local instance : ∀ n : ℤ, Projective (source.X n) := fun _ => inferInstance

local instance : source.IsKProjective :=
  CochainComplex.zeroDifferentialComplex_isKProjective (fun _ => A)

private def p : SourceModel source := SourceModel.identity source

private abbrev output := p.scalarComplex f

local instance : output.IsKProjective := p.scalarKProjective f

private theorem source_not_boundedAbove (d : ℤ) : ¬ source.IsStrictlyLE d := by
  intro h
  letI : source.IsStrictlyLE d := h
  have hz := source.isZero_of_isStrictlyLE d (d + 1) (by omega)
  have hid : (𝟙 A : A ⟶ A) = 0 := hz.eq_of_src _ _
  exact (by decide : (1 : ℤ) ≠ 0) (ConcreteCategory.congr_hom hid (1 : ℤ))

private theorem source_not_boundedBelow (d : ℤ) : ¬ source.IsStrictlyGE d := by
  intro h
  letI : source.IsStrictlyGE d := h
  have hz := source.isZero_of_isStrictlyGE d (d - 1) (by omega)
  have hid : (𝟙 A : A ⟶ A) = 0 := hz.eq_of_src _ _
  exact (by decide : (1 : ℤ) ≠ 0) (ConcreteCategory.congr_hom hid (1 : ℤ))

private theorem scalar_not_flat : ¬ Module.Flat ℤ ((ModuleCat.restrictScalars f).obj B) := by
  intro h
  letI := h
  have hr : IsRegular (2 : ℤ) :=
    ⟨by intro x y hxy; exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hxy,
     by intro x y hxy; exact mul_right_cancel₀ (by decide : (2 : ℤ) ≠ 0) hxy⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := (ModuleCat.restrictScalars f).obj B) hr
  have hz : (2 : ℤ) • (1 : (ModuleCat.restrictScalars f).obj B) = (2 : ℤ) • 0 := by decide
  exact (by decide : (1 : S) ≠ 0) (hi hz)

private def unitInputMap : A ⟶ (ModuleCat.restrictScalars f).obj B :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ((ModuleCat.restrictScalars f).obj B) (1 : S))

private def unitOutputMap : F.obj A ⟶ B :=
  (ModuleCat.ExtendScalars.homEquiv f).symm unitInputMap

private def unitTensor : F.obj A := (ModuleCat.ExtendScalars.Unit.map f (X := A)).hom (1 : ℤ)

private theorem unitOutputMap_unitTensor : unitOutputMap.hom unitTensor = 1 := by
  have h := (ModuleCat.ExtendScalars.homEquiv f).apply_symm_apply unitInputMap
  have he := ConcreteCategory.congr_hom h (1 : ℤ)
  change unitOutputMap.hom unitTensor = unitInputMap.hom (1 : ℤ) at he
  simpa [unitInputMap] using he

private theorem unitTensor_ne_zero : unitTensor ≠ 0 := by
  intro h
  have hz := congrArg unitOutputMap.hom h
  rw [map_zero] at hz
  exact (by decide : (1 : S) ≠ 0) (unitOutputMap_unitTensor.symm.trans hz)

private theorem output_not_boundedAbove (d : ℤ) : ¬ output.IsStrictlyLE d := by
  intro h
  letI : output.IsStrictlyLE d := h
  have hz := output.isZero_of_isStrictlyLE d (d + 1) (by omega)
  have hid : (𝟙 (F.obj A) : F.obj A ⟶ F.obj A) = 0 := hz.eq_of_src _ _
  exact unitTensor_ne_zero (ConcreteCategory.congr_hom hid unitTensor)

private theorem output_not_boundedBelow (d : ℤ) : ¬ output.IsStrictlyGE d := by
  intro h
  letI : output.IsStrictlyGE d := h
  have hz := output.isZero_of_isStrictlyGE d (d - 1) (by omega)
  have hid : (𝟙 (F.obj A) : F.obj A ⟶ F.obj A) = 0 := hz.eq_of_src _ _
  exact unitTensor_ne_zero (ConcreteCategory.congr_hom hid unitTensor)

private def homologyCoordinates (n : ℤ) : output.homology n ≅ F.obj A :=
  scalarZeroDifferentialHomologyIso f source (fun _ _ => rfl) n

private def xi (n : ℤ) : output.homology n := (homologyCoordinates n).inv.hom unitTensor

private def readout (n : ℤ) : output.homology n ⟶ B :=
  (homologyCoordinates n).hom ≫ unitOutputMap

private theorem readout_xi (n : ℤ) : (readout n).hom (xi n) = 1 := by
  change unitOutputMap.hom ((homologyCoordinates n).hom.hom
    ((homologyCoordinates n).inv.hom unitTensor)) = 1
  rw [ModuleCat.hom_inv_apply, unitOutputMap_unitTensor]

private theorem xi_ne_zero (n : ℤ) : xi n ≠ 0 := by
  intro h
  have hz := congrArg (readout n).hom h
  rw [map_zero] at hz
  exact (by decide : (1 : S) ≠ 0) ((readout_xi n).symm.trans hz)

private def inputTwoMap : source ⟶ source := (2 : ℕ) • 𝟙 source

private theorem outputTwoMap_zero : (F.mapHomologicalComplex (.up ℤ)).map inputTwoMap = 0 := by
  rw [inputTwoMap, Functor.map_nsmul, Functor.map_id]
  apply HomologicalComplex.Hom.ext
  intro n
  change (2 : ℕ) • (𝟙 (output.X n) : output.X n ⟶ output.X n) = 0
  ext x
  change (2 : ℕ) • x = 0
  rw [← Nat.cast_smul_eq_nsmul (R := S), show (2 : S) = 0 by decide, zero_smul]

example : source.IsKProjective ∧ output.IsKProjective := ⟨inferInstance, inferInstance⟩

example (d : ℤ) : ¬ source.IsStrictlyLE d ∧ ¬ source.IsStrictlyGE d :=
  ⟨source_not_boundedAbove d, source_not_boundedBelow d⟩

example (d : ℤ) : ¬ output.IsStrictlyLE d ∧ ¬ output.IsStrictlyGE d :=
  ⟨output_not_boundedAbove d, output_not_boundedBelow d⟩

example : ¬ Module.Flat ℤ ((ModuleCat.restrictScalars f).obj B) := scalar_not_flat

example (n : ℤ) : xi n ≠ 0 ∧ (readout n).hom (xi n) = 1 := ⟨xi_ne_zero n, readout_xi n⟩

example (n : ℤ) :
    (HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map inputTwoMap) n).hom
      (xi n) = 0 ∧ xi n ≠ 0 := by
  rw [outputTwoMap_zero, HomologicalComplex.homologyMap_zero]
  exact ⟨rfl, xi_ne_zero n⟩

section Derived

variable [HasDerivedCategory (ModuleCat.{0} ℤ)] [HasDerivedCategory (ModuleCat.{0} S)]

private theorem scalarModelTwoMap_zero :
    sourceModelMappedMap F p p (DerivedCategory.Q.map inputTwoMap) = 0 := by
  rw [sourceModelMappedMap_identity_source, outputTwoMap_zero, Functor.map_zero]

example : sourceModelMappedMap F p p (DerivedCategory.Q.map inputTwoMap) = 0 := scalarModelTwoMap_zero

example (P : SourceModelFamily (R := ℤ)) :
    (sourceDerivedFunctor F P).obj (DerivedCategory.Q.obj source) ≅ DerivedCategory.Q.obj output :=
  sourceDerivedComputeAnyModel F P p

example (P : SourceModelFamily (R := ℤ)) :
    (sourceDerivedFunctor F P).map (DerivedCategory.Q.map inputTwoMap) = 0 := by
  apply (cancel_mono (sourceDerivedComputeAnyModel F P p).hom).1
  rw [sourceDerivedComputeAnyModel_naturality, scalarModelTwoMap_zero,
    Limits.comp_zero, Limits.zero_comp]

example (q : SourceModel source) :
    DerivedCategory.Q.obj output ≅ DerivedCategory.Q.obj (q.scalarComplex f) :=
  sourceModelMappedComparisonIso F p q

end Derived

end MathlibExtTest.DerivedTensor.UnboundedKProjectiveScalarIntegral
