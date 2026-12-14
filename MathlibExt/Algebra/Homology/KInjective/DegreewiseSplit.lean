/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit

/-!
# K-injectives and degreewise split exact sequences

The explicit degreewise splittings determine a distinguished triangle in the
homotopy category. The right orthogonal of the acyclic complexes is triangulated,
which gives every two-of-three implication for K-injectivity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- In a degreewise split short complex, K-injectivity of the middle and right
complexes implies K-injectivity of the left complex. -/
lemma isKInjective_of_degreewiseSplit₂₃
    (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (h₂ : S.X₂.IsKInjective) (h₃ : S.X₃.IsKInjective) : S.X₁.IsKInjective := by
  rw [isKInjective_iff_rightOrthogonal]
  exact ((HomotopyCategory.subcategoryAcyclic C).rightOrthogonal).ext_of_isTriangulatedClosed₁
    (trianglehOfDegreewiseSplit S σ) (trianglehOfDegreewiseSplit_distinguished S σ)
    ((isKInjective_iff_rightOrthogonal S.X₂).1 h₂)
    ((isKInjective_iff_rightOrthogonal S.X₃).1 h₃)

/-- In a degreewise split short complex, K-injectivity of the left and right
complexes implies K-injectivity of the middle complex. -/
lemma isKInjective_of_degreewiseSplit₁₃
    (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (h₁ : S.X₁.IsKInjective) (h₃ : S.X₃.IsKInjective) : S.X₂.IsKInjective := by
  rw [isKInjective_iff_rightOrthogonal]
  exact ((HomotopyCategory.subcategoryAcyclic C).rightOrthogonal).ext_of_isTriangulatedClosed₂
    (trianglehOfDegreewiseSplit S σ) (trianglehOfDegreewiseSplit_distinguished S σ)
    ((isKInjective_iff_rightOrthogonal S.X₁).1 h₁)
    ((isKInjective_iff_rightOrthogonal S.X₃).1 h₃)

/-- In a degreewise split short complex, K-injectivity of the left and middle
complexes implies K-injectivity of the right complex. -/
lemma isKInjective_of_degreewiseSplit₁₂
    (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (h₁ : S.X₁.IsKInjective) (h₂ : S.X₂.IsKInjective) : S.X₃.IsKInjective := by
  rw [isKInjective_iff_rightOrthogonal]
  exact ((HomotopyCategory.subcategoryAcyclic C).rightOrthogonal).ext_of_isTriangulatedClosed₃
    (trianglehOfDegreewiseSplit S σ) (trianglehOfDegreewiseSplit_distinguished S σ)
    ((isKInjective_iff_rightOrthogonal S.X₁).1 h₁)
    ((isKInjective_iff_rightOrthogonal S.X₂).1 h₂)

end CochainComplex
