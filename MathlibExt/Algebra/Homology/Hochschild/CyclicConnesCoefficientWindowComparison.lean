/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesSBICoefficientComparison
public import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.Tactic

/-!
# Actual coefficient long-exact window comparison

The native five-arrow homology-sequence windows of the two actual coefficient
short exact sequences are isomorphic. Every component is earned from the mapped
prefix/full homotopy equivalence or the actual tail quasi-isomorphism. The central
arrow is the original short-exact connecting map, so the isomorphism preserves
the actual SBI boundary square.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory HomologicalComplex

universe u v w

namespace ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
local notation "E" => ModuleCat.{max u v w} k
local notation "c" => ComplexShape.down ℕ

/-- The actual native five-arrow window map of the coefficient comparison. -/
def coefficientWindowMap (M : ModuleCat.{max u w} k) (n : ℕ) :
    HomologicalComplex.HomologySequence.composableArrows₅
        (alternatingCoefficientSequence_shortExact k A M) (n + 1) n rfl ⟶
      HomologicalComplex.HomologySequence.composableArrows₅
        (regularCoefficientSequence_shortExact k A M) (n + 1) n rfl :=
  HomologicalComplex.HomologySequence.mapComposableArrows₅
    ((coefficientSequenceComparison k A).app M)
    (alternatingCoefficientSequence_shortExact k A M)
    (regularCoefficientSequence_shortExact k A M) (n + 1) n rfl

/-- All six component maps of the actual long-exact window are isomorphisms. -/
instance coefficientWindowMap_isIso (M : ModuleCat.{max u w} k) (n : ℕ) :
    IsIso (coefficientWindowMap k A M n) := by
  letI : QuasiIso ((coefficientSequenceComparison k A).app M).τ₁ :=
    (coefficientPrefixHomotopyEquiv k A M).quasiIso_hom
  letI : QuasiIso ((coefficientSequenceComparison k A).app M).τ₂ :=
    (coefficientFullHomotopyEquiv k A M).quasiIso_hom
  apply (NatTrans.isIso_iff_isIso_app).mpr
  intro i
  fin_cases i
  · change IsIso (HomologicalComplex.homologyMap
      ((coefficientSequenceComparison k A).app M).τ₁ (n + 1))
    infer_instance
  · change IsIso (HomologicalComplex.homologyMap
      ((coefficientSequenceComparison k A).app M).τ₂ (n + 1))
    infer_instance
  · change IsIso (HomologicalComplex.homologyMap
      ((coefficientSequenceComparison k A).app M).τ₃ (n + 1))
    infer_instance
  · change IsIso (HomologicalComplex.homologyMap
      ((coefficientSequenceComparison k A).app M).τ₁ n)
    infer_instance
  · change IsIso (HomologicalComplex.homologyMap
      ((coefficientSequenceComparison k A).app M).τ₂ n)
    infer_instance
  · change IsIso (HomologicalComplex.homologyMap
      ((coefficientSequenceComparison k A).app M).τ₃ n)
    infer_instance

/-- The computed actual long-exact window isomorphism. -/
def coefficientWindowIso (M : ModuleCat.{max u w} k) (n : ℕ) :=
  asIso (coefficientWindowMap k A M n)

/-- The actual comparison windows are natural in arbitrary coefficient maps.
The proof uses the original coefficient short-complex naturality square. -/
@[reassoc]
theorem coefficientWindow_naturality {M N : ModuleCat.{max u w} k}
    (f : M ⟶ N) (n : ℕ) :
    coefficientWindowMap k A M n ≫
        HomologicalComplex.HomologySequence.mapComposableArrows₅
          ((regularCoefficientSequence k A).map f)
          (regularCoefficientSequence_shortExact k A M)
          (regularCoefficientSequence_shortExact k A N) (n + 1) n rfl =
      HomologicalComplex.HomologySequence.mapComposableArrows₅
          ((alternatingCoefficientSequence k A).map f)
          (alternatingCoefficientSequence_shortExact k A M)
          (alternatingCoefficientSequence_shortExact k A N) (n + 1) n rfl ≫
        coefficientWindowMap k A N n := by
  have h := (coefficientSequenceComparison k A).naturality f
  apply NatTrans.ext
  funext i
  fin_cases i
  all_goals
    first
    | change HomologicalComplex.homologyMap
        ((coefficientSequenceComparison k A).app M).τ₁ _ ≫
        HomologicalComplex.homologyMap ((regularCoefficientSequence k A).map f).τ₁ _ = _
      have e := congrArg (fun φ => φ.τ₁) h
      simpa only [ShortComplex.comp_τ₁, HomologicalComplex.homologyMap_comp] using
        congrArg (fun a => HomologicalComplex.homologyMap a _) e.symm
    | change HomologicalComplex.homologyMap
        ((coefficientSequenceComparison k A).app M).τ₂ _ ≫
        HomologicalComplex.homologyMap ((regularCoefficientSequence k A).map f).τ₂ _ = _
      have e := congrArg (fun φ => φ.τ₂) h
      simpa only [ShortComplex.comp_τ₂, HomologicalComplex.homologyMap_comp] using
        congrArg (fun a => HomologicalComplex.homologyMap a _) e.symm
    | change HomologicalComplex.homologyMap
        ((coefficientSequenceComparison k A).app M).τ₃ _ ≫
        HomologicalComplex.homologyMap ((regularCoefficientSequence k A).map f).τ₃ _ = _
      have e := congrArg (fun φ => φ.τ₃) h
      simpa only [ShortComplex.comp_τ₃, HomologicalComplex.homologyMap_comp] using
        congrArg (fun a => HomologicalComplex.homologyMap a _) e.symm

end ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison
