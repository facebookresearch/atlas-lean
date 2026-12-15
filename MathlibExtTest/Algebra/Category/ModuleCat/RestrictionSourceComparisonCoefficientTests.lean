/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactSourceAcyclicityCriterion
public import MathlibExtTest.Algebra.Category.ModuleCat.NoninjectiveExactSourceReaderTests

/-!
# Restriction comparison, original coefficients and the missing acyclicity condition

The regular ZMod 3 module is an injective source object, but its restricted
integer-module image is not Hom(ℤ/3,-)-acyclic. Thus the sharp comparison
criterion rejects a full family of source-comparison isomorphisms.

The original scalar-three coefficient commutes with the normalized comparison
on both the source and target coefficient routes. On the same native single
complex, its specified cochain-degree-two/derived-degree-zero reader is zero,
while the original unmodified reader retains its nonzero class.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.RestrictionSourceComparisonCoefficient

open ThreeLocalizationDerivedCoefficients ThreeLocalizationUnitAndBoundary
open ThreeTargetsNonflatPresentation NoninvertibleSourceCoefficientReader
open NoninjectiveExactSourceReader
open CategoryTheory.Functor.RightDerived

/-- The injective regular field module witnesses failure of the actual acyclicity condition. -/
theorem restriction_T_not_injective_acyclic :
    ¬ (∀ (I : C₃), Injective I → ∀ n : ℕ,
      IsZero ((T.rightDerived (n + 1)).obj (S.obj I))) := by
  intro h
  exact target_degreeOne_not_isZero (h Y (fieldModule_injective Y) 0)

/-- The sharp criterion forbids a full family of comparison Isos for this exact restriction. -/
theorem restriction_comparisons_not_all_isIso :
    ¬ (∀ n : ℕ, IsIso (rightDerivedExactSourceMap S P T (𝟙 P) n)) := by
  intro h
  apply restriction_T_not_injective_acyclic
  exact (rightDerivedExactSourceMap_all_isIso_iff_injective_acyclicity S P T
    (Iso.refl P)).mp h

/-- The source coefficient is the original scalar-three map precomposed with restriction. -/
abbrev restrictedSourceThree : P ⟶ P := Functor.whiskerLeft S sourceThree

/-- Source coefficient naturality uses the same normalized comparison in every degree. -/
theorem restrictedSourceThree_source_comparison (n : ℕ) :
    NatTrans.rightDerived restrictedSourceThree n ≫
        rightDerivedExactSourceMap S P T (𝟙 P) n =
      rightDerivedExactSourceMap S P T restrictedSourceThree n := by
  simpa only [Category.comp_id] using
    rightDerivedExactSourceMap_source_naturality S P P T restrictedSourceThree (𝟙 P) n

/-- The coefficient route after restriction gives that identical comparison map. -/
theorem restrictedSourceThree_target_comparison (n : ℕ) :
    rightDerivedExactSourceMap S P T (𝟙 P) n ≫
        Functor.whiskerLeft S (NatTrans.rightDerived sourceThree n) =
      rightDerivedExactSourceMap S P T restrictedSourceThree n := by
  simpa only [Category.id_comp] using
    rightDerivedExactSourceMap_coefficient_naturality S P T T sourceThree (𝟙 P) n

/-- The two actual source/target coefficient routes commute without an outcome-Iso premise. -/
theorem restrictedSourceThree_comparison_square (n : ℕ) :
    NatTrans.rightDerived restrictedSourceThree n ≫
        rightDerivedExactSourceMap S P T (𝟙 P) n =
      rightDerivedExactSourceMap S P T (𝟙 P) n ≫
        Functor.whiskerLeft S (NatTrans.rightDerived sourceThree n) :=
  (restrictedSourceThree_source_comparison n).trans
    (restrictedSourceThree_target_comparison n).symm

/-- The actual scalar-three coefficient component is zero on the original restricted module. -/
theorem restrictedSourceThree_app_zero (M : C₃) : restrictedSourceThree.app M = 0 :=
  congrArg (fun η : T ⟶ T => η.app (S.obj M)) sourceThree_globally_zero

/-- The original degree-zero coefficient map is zero by native unit normalization. -/
theorem restrictedSourceThree_derived_zero :
    (NatTrans.rightDerived restrictedSourceThree 0).app Y = 0 := by
  have h := NatTrans.rightDerived_zeroIsoSelf restrictedSourceThree Y
  rw [restrictedSourceThree_app_zero, comp_zero] at h
  apply (cancel_mono (P.rightDerivedZeroIsoSelf.hom.app Y)).mp
  simpa only [zero_comp] using h

/-- The actual mapped cochain coefficient is zero on the same original single complex. -/
theorem restrictedSourceThree_cochain_zero :
    (NatTrans.mapHomologicalComplex restrictedSourceThree (.up ℕ)).app K = 0 := by
  ext j
  exact restrictedSourceThree_app_zero (K.X j)

/-- The specified original degree-two/degree-zero reader has its actual coefficient square. -/
theorem restrictedSourceThree_original_reader_square :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex restrictedSourceThree (.up ℕ)).app K) 2 ≫
        originalReader =
      originalReader ≫ (NatTrans.rightDerived restrictedSourceThree 0).app Y := by
  rw [restrictedSourceThree_cochain_zero, HomologicalComplex.homologyMap_zero,
    restrictedSourceThree_derived_zero, zero_comp, comp_zero]

/-- The same specified square is retained by the canonical exact-source comparison. -/
theorem restrictedSourceThree_exact_source_reader_square :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex restrictedSourceThree (.up ℕ)).app K) 2 ≫
        cochainReaderExactSourceTransport S P T (𝟙 P) (.up ℕ) 2 K 0 Y originalReader =
      cochainReaderExactSourceTransport S P T restrictedSourceThree (.up ℕ) 2 K 0 Y
        originalReader := by
  have h := congrArg (fun η => η.app Y) (restrictedSourceThree_source_comparison 0)
  change (NatTrans.rightDerived restrictedSourceThree 0).app Y ≫
      (rightDerivedExactSourceMap S P T (𝟙 P) 0).app Y =
    (rightDerivedExactSourceMap S P T restrictedSourceThree 0).app Y at h
  change HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex restrictedSourceThree (.up ℕ)).app K) 2 ≫
      (originalReader ≫ (rightDerivedExactSourceMap S P T (𝟙 P) 0).app Y) =
    originalReader ≫ (rightDerivedExactSourceMap S P T restrictedSourceThree 0).app Y
  rw [← Category.assoc, restrictedSourceThree_original_reader_square, Category.assoc, h]

/-- The scalar-three source comparison kills the same original cochain-to-derived reader. -/
theorem restrictedSourceThree_originalReader_zero :
    cochainReaderExactSourceTransport S P T restrictedSourceThree (.up ℕ) 2 K 0 Y
      originalReader = 0 := by
  have h := cochainReaderExactSourceTransport_unit S P T restrictedSourceThree
    (.up ℕ) 2 K Y originalHomologyIso.hom
  simpa only [originalReader, restrictedSourceThree_app_zero, comp_zero, zero_comp] using h

/-- This zero reader annihilates the original class that the unmodified reader retains. -/
theorem restrictedSourceThree_kills_originalClass :
    cochainReaderExactSourceTransport S P T restrictedSourceThree (.up ℕ) 2 K 0 Y
      originalReader originalClass = 0 := by
  simp only [restrictedSourceThree_originalReader_zero]

/-- The comparison at an injective source object detects the exact missing derived target. -/
theorem restriction_degreeOne_exact_criterion :
    IsIso ((rightDerivedExactSourceMap S P T (𝟙 P) 1).app Y) ↔
      IsZero ((T.rightDerived 1).obj (S.obj Y)) := by
  letI := fieldModule_injective Y
  exact rightDerivedExactSourceMap_isIso_iff_at_injective S P T (𝟙 P) 0 Y

end MathlibExtTest.RestrictionSourceComparisonCoefficient
