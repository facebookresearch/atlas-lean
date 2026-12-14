/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Embedding.TruncGEHomology

/-!
# Quotient comparisons for nested smart truncations

Let two truncation embeddings have nested ranges. Truncation to the larger
range maps canonically onto truncation to the smaller range. The comparison
factors the native quotient projections, is natural in the complex, and
satisfies identity and composition laws. These constructions require only
zero morphisms, a zero object, and homology of the complexes involved.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w₁ w₂ w₃ w

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
    {I₁ : Type w₁} {I₂ : Type w₂} {I₃ : Type w₃} {I : Type w}
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c₃ : ComplexShape I₃}
    {c : ComplexShape I}
    (e₁ : c₁.Embedding c) (e₂ : c₂.Embedding c)
    [e₁.IsTruncGE] [e₂.IsTruncGE]

/-- Truncation to a smaller range is strictly supported on any larger range. -/
theorem truncGE_strictlySupported_of_range (K : HomologicalComplex C c) [∀ i, K.HasHomology i]
    (h₁₂ : Set.range e₁.f ⊆ Set.range e₂.f) :
    (K.truncGE e₁).IsStrictlySupported e₂ := by
  constructor
  intro i hi
  apply isZero_X_of_isStrictlySupported (K.truncGE e₁) e₁ i
  intro j hj
  obtain ⟨k, hk⟩ := h₁₂ ⟨j, rfl⟩
  exact hi k (hk.trans hj)

/-- The quotient comparison from a larger smart truncation to a smaller one. -/
def truncGEComparison (K : HomologicalComplex C c) [∀ i, K.HasHomology i]
    (h₁₂ : Set.range e₁.f ⊆ Set.range e₂.f) : K.truncGE e₂ ⟶ K.truncGE e₁ := by
  letI := truncGE_strictlySupported_of_range e₁ e₂ K h₁₂
  exact truncGEMap (K.πTruncGE e₁) e₂ ≫ inv ((K.truncGE e₁).πTruncGE e₂)

/-- The comparison factors the original quotient projection. -/
@[reassoc]
theorem πTruncGE_truncGEComparison (K : HomologicalComplex C c) [∀ i, K.HasHomology i]
    (h₁₂ : Set.range e₁.f ⊆ Set.range e₂.f) :
    K.πTruncGE e₂ ≫ truncGEComparison e₁ e₂ K h₁₂ = K.πTruncGE e₁ := by
  letI := truncGE_strictlySupported_of_range e₁ e₂ K h₁₂
  dsimp only [truncGEComparison]
  rw [← Category.assoc, πTruncGE_naturality, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

/-- Factoring the quotient projection uniquely determines the comparison. -/
theorem eq_truncGEComparison_iff (K : HomologicalComplex C c) [∀ i, K.HasHomology i]
    (h₁₂ : Set.range e₁.f ⊆ Set.range e₂.f) (f : K.truncGE e₂ ⟶ K.truncGE e₁) :
    f = truncGEComparison e₁ e₂ K h₁₂ ↔ K.πTruncGE e₂ ≫ f = K.πTruncGE e₁ := by
  rw [← πTruncGE_truncGEComparison e₁ e₂ K h₁₂]
  exact (cancel_epi (K.πTruncGE e₂)).symm

/-- Nested smart-truncation comparisons are epimorphisms. -/
instance truncGEComparison_epi (K : HomologicalComplex C c) [∀ i, K.HasHomology i]
    (h₁₂ : Set.range e₁.f ⊆ Set.range e₂.f) :
    Epi (truncGEComparison e₁ e₂ K h₁₂) := by
  constructor
  intro T f g h
  apply (cancel_epi (K.πTruncGE e₁)).1
  have h' := congrArg (fun m => K.πTruncGE e₂ ≫ m) h
  simpa only [← Category.assoc, πTruncGE_truncGEComparison] using h'

/-- Comparing a truncation with itself gives the identity. -/
theorem truncGEComparison_id (K : HomologicalComplex C c) [∀ i, K.HasHomology i] :
    truncGEComparison e₁ e₁ K (fun _ h => h) = 𝟙 _ := by
  apply (cancel_epi (K.πTruncGE e₁)).1
  rw [πTruncGE_truncGEComparison, Category.comp_id]

/-- Comparison through an intermediate range equals direct comparison. -/
theorem truncGEComparison_comp (e₃ : c₃.Embedding c) [e₃.IsTruncGE]
    (K : HomologicalComplex C c) [∀ i, K.HasHomology i]
    (h₁₂ : Set.range e₁.f ⊆ Set.range e₂.f)
    (h₂₃ : Set.range e₂.f ⊆ Set.range e₃.f) :
    truncGEComparison e₂ e₃ K h₂₃ ≫ truncGEComparison e₁ e₂ K h₁₂ =
      truncGEComparison e₁ e₃ K (fun _ h => h₂₃ (h₁₂ h)) := by
  apply (cancel_epi (K.πTruncGE e₃)).1
  rw [← Category.assoc, πTruncGE_truncGEComparison,
    πTruncGE_truncGEComparison, πTruncGE_truncGEComparison]

/-- Quotient comparisons commute with arbitrary morphisms of complexes. -/
@[reassoc]
theorem truncGEComparison_naturality {K L : HomologicalComplex C c}
    [∀ i, K.HasHomology i] [∀ i, L.HasHomology i] (f : K ⟶ L)
    (h₁₂ : Set.range e₁.f ⊆ Set.range e₂.f) :
    truncGEMap f e₂ ≫ truncGEComparison e₁ e₂ L h₁₂ =
      truncGEComparison e₁ e₂ K h₁₂ ≫ truncGEMap f e₁ := by
  apply (cancel_epi (K.πTruncGE e₂)).1
  calc
    K.πTruncGE e₂ ≫ (truncGEMap f e₂ ≫ truncGEComparison e₁ e₂ L h₁₂) =
        (f ≫ L.πTruncGE e₂) ≫ truncGEComparison e₁ e₂ L h₁₂ := by
      rw [← Category.assoc, πTruncGE_naturality]
    _ = f ≫ L.πTruncGE e₁ := by
      rw [Category.assoc, πTruncGE_truncGEComparison]
    _ = K.πTruncGE e₁ ≫ truncGEMap f e₁ := (πTruncGE_naturality f e₁).symm
    _ = K.πTruncGE e₂ ≫ (truncGEComparison e₁ e₂ K h₁₂ ≫ truncGEMap f e₁) := by
      rw [← Category.assoc, πTruncGE_truncGEComparison]

/-- Nested truncation comparisons form a natural transformation of truncation functors. -/
def truncGEComparisonNatTrans [CategoryWithHomology C] (h₁₂ : Set.range e₁.f ⊆ Set.range e₂.f) :
    e₂.truncGEFunctor C ⟶ e₁.truncGEFunctor C where
  app K := truncGEComparison e₁ e₂ K h₁₂
  naturality f := truncGEComparison_naturality e₁ e₂ f h₁₂

end HomologicalComplex
