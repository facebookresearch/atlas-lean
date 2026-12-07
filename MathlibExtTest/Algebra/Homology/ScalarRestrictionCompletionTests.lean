/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExtTest.Algebra.Homology.NegativeCyclicCompletionFixture

/-!
# Actual scalar restriction of nonflat negative-cyclic completion

The ring map ℤ→F₂ is noninjective and F₂ is nonflat over ℤ.
Scalar restriction nevertheless preserves the native tower product and
sequential limit. The actual negative-product completion square retains
an arbitrarily late polynomial coordinate under this scalar change.
No flatness of F₂ and no assumed coefficient comparison isomorphism enter.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic
open MathlibExtTest.NegativeCyclicCompletionFixture

namespace MathlibExtTest.ScalarRestrictionCompletionTests

private def ringMap : ℤ →+* F2 := Int.castRingHom F2
private abbrev M := model fieldPolynomial
private abbrev A := ColumnTower.tower M
private abbrev Φ := ModuleCat.restrictScalars ringMap
private abbrev F := Φ.mapHomologicalComplex (.up ℤ)
private abbrev AR := A ⋙ F
private abbrev eL := ModuleCat.ScalarRestrictionCompletion.limitIso ringMap A
private abbrev eH := ModuleCat.ScalarRestrictionCompletion.holimIso ringMap A
private abbrev x := everywhere fieldPolynomial (Polynomial.X : polynomial)

example : ringMap 2 = 0 := by norm_num [ringMap]

example : ¬ Function.Injective ringMap := by
  intro h
  have he : (2 : ℤ) = 0 := h (by norm_num [ringMap])
  norm_num at he

example : ¬ Module.Flat ℤ F2 := by
  intro h
  letI : Module.Flat ℤ F2 := h
  have hr : IsRegular (2 : ℤ) := by constructor <;> intro x y h <;> omega
  have hi : Function.Injective (fun a : F2 => (2 : ℤ) • a) :=
    Module.Flat.isSMulRegular_of_isRegular hr
  have he : (1 : F2) = 0 := hi (by norm_num)
  exact one_ne_zero he

example : IsIso eL.hom := by infer_instance
example : IsIso eH.hom := by infer_instance

example :
    F.map (CochainComplex.sequentialLimitToHomotopyLimit A) ≫ eH.hom =
      eL.hom ≫ CochainComplex.sequentialLimitToHomotopyLimit AR :=
  ModuleCat.ScalarRestrictionCompletion.comparison ringMap A

example :
    eL.inv ≫ F.map (CochainComplex.sequentialLimitToHomotopyLimit A) =
      CochainComplex.sequentialLimitToHomotopyLimit AR ≫ eH.inv :=
  ModuleCat.ScalarRestrictionCompletion.comparison_inverse ringMap A

private def restrictedComparison :
    F.obj M.complex ⟶ CochainComplex.sequentialHomotopyLimit AR :=
  F.map (HomotopyCompletion.comparison M) ≫ eH.hom

private theorem restricted_first_projection (k : ℕ) :
    (restrictedComparison.f 0) ≫
        CochainComplex.sequentialHomotopyLimitFirst AR 0 ≫
        (Pi.π (fun k : ℕ => AR.obj (op k)) k).f 0 =
      Φ.map ((FiniteColumns.projection M k).f 0) := by
  simp only [restrictedComparison, HomologicalComplex.comp_f, Category.assoc]
  rw [ModuleCat.ScalarRestrictionCompletion.holimIso_first, ← Category.assoc]
  have hp := congrArg (fun φ => φ.f 0)
    (piComparison_π F (fun k : ℕ => A.obj (op k)) k)
  rw [Category.assoc, hp]
  simp only [Functor.mapHomologicalComplex_map_f]
  rw [← Φ.map_comp, ← Φ.map_comp]
  exact congrArg Φ.map (HomotopyCompletion.comparison_first_projection M 0 k)

private def readRestricted (i : ℕ) :
    (CochainComplex.sequentialHomotopyLimit AR).X 0 ⟶
      (Φ.obj (pair fieldPolynomial)) :=
  CochainComplex.sequentialHomotopyLimitFirst AR 0 ≫
    (Pi.π (fun k : ℕ => AR.obj (op k)) (i + 1)).f 0 ≫
    Φ.map (ModuleCat.ofHom (LinearMap.proj ⟨i, Nat.lt_succ_self i⟩))

private theorem readRestricted_value (i : ℕ) :
    readRestricted i (restrictedComparison.f 0 x) =
      ((Polynomial.X : polynomial), 0) := by
  have h := ConcreteCategory.congr_hom (restricted_first_projection (i + 1)) x
  have hc := congrArg (fun v => v ⟨i, Nat.lt_succ_self i⟩) h
  simpa [readRestricted, ModuleCat.restrictScalars.map_apply,
    FiniteColumns.projection_f, FiniteColumns.restrict, x, everywhere, model] using hc

example : (readRestricted 137 (restrictedComparison.f 0 x)).1 =
    (Polynomial.X : polynomial) :=
  congrArg Prod.fst (readRestricted_value 137)

example : ((readRestricted 137 (restrictedComparison.f 0 x)).1).coeff 1 = 1 := by
  rw [readRestricted_value]
  norm_num

example : readRestricted 137 (restrictedComparison.f 0 x) ≠ 0 := by
  intro h
  have hc := congrArg Prod.fst h
  rw [readRestricted_value] at hc
  exact Polynomial.X_ne_zero hc

example :
    eH.inv.f 0 (eH.hom.f 0
      ((HomotopyCompletion.comparison M).f 0 x)) =
      ((HomotopyCompletion.comparison M).f 0 x) := by
  have h := congrArg (fun φ => φ.f 0) eH.hom_inv_id
  exact ConcreteCategory.congr_hom h _

example :
    restrictedComparison.f 0 ≫ CochainComplex.sequentialHomotopyLimitSecond AR 0 = 0 := by
  simp only [restrictedComparison, HomologicalComplex.comp_f,
    ModuleCat.ScalarRestrictionCompletion.holimIso,
    CochainComplex.sequentialHomotopyLimitCoefficientIso_hom, Category.assoc]
  rw [CochainComplex.sequentialHomotopyLimitCoefficientMap_second,
    ← Category.assoc]
  simp only [Functor.mapHomologicalComplex_map_f]
  rw [← Φ.map_comp, HomotopyCompletion.comparison_second, Φ.map_zero, zero_comp]

end MathlibExtTest.ScalarRestrictionCompletionTests
