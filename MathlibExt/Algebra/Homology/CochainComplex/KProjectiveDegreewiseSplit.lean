/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit

/-!
# K-projectives in degreewise split triangles

The actual degreewise splittings determine a native distinguished triangle
in the homotopy category. Its left orthogonal to the acyclic complexes is
triangulated, so any two K-projective vertices imply the third.

All arrows and their signs are those of the native triangle constructed from
the short complex. No boundedness or countable coproduct hypothesis is used.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- K-projectivity of the middle and right vertices of an actual degreewise
split short complex implies K-projectivity of its left vertex. -/
theorem isKProjective_of_degreewiseSplit₂₃ (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (.up ℤ) n)).Splitting)
    (h₂ : S.X₂.IsKProjective) (h₃ : S.X₃.IsKProjective) : S.X₁.IsKProjective := by
  rw [isKProjective_iff_leftOrthogonal]
  exact ((HomotopyCategory.subcategoryAcyclic C).leftOrthogonal).ext_of_isTriangulatedClosed₁
    (trianglehOfDegreewiseSplit S σ) (trianglehOfDegreewiseSplit_distinguished S σ)
    ((isKProjective_iff_leftOrthogonal S.X₂).1 h₂)
    ((isKProjective_iff_leftOrthogonal S.X₃).1 h₃)

/-- K-projectivity of the left and right vertices of an actual degreewise
split short complex implies K-projectivity of its middle vertex. -/
theorem isKProjective_of_degreewiseSplit₁₃ (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (.up ℤ) n)).Splitting)
    (h₁ : S.X₁.IsKProjective) (h₃ : S.X₃.IsKProjective) : S.X₂.IsKProjective := by
  rw [isKProjective_iff_leftOrthogonal]
  exact ((HomotopyCategory.subcategoryAcyclic C).leftOrthogonal).ext_of_isTriangulatedClosed₂
    (trianglehOfDegreewiseSplit S σ) (trianglehOfDegreewiseSplit_distinguished S σ)
    ((isKProjective_iff_leftOrthogonal S.X₁).1 h₁)
    ((isKProjective_iff_leftOrthogonal S.X₃).1 h₃)

/-- K-projectivity of the left and middle vertices of an actual degreewise
split short complex implies K-projectivity of its right vertex. -/
theorem isKProjective_of_degreewiseSplit₁₂ (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (.up ℤ) n)).Splitting)
    (h₁ : S.X₁.IsKProjective) (h₂ : S.X₂.IsKProjective) : S.X₃.IsKProjective := by
  rw [isKProjective_iff_leftOrthogonal]
  exact ((HomotopyCategory.subcategoryAcyclic C).leftOrthogonal).ext_of_isTriangulatedClosed₃
    (trianglehOfDegreewiseSplit S σ) (trianglehOfDegreewiseSplit_distinguished S σ)
    ((isKProjective_iff_leftOrthogonal S.X₁).1 h₁)
    ((isKProjective_iff_leftOrthogonal S.X₂).1 h₂)

end CochainComplex
