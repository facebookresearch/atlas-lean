/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated

/-!
# Native finite-cone and degreewise-split closure of K-injective complexes

The existing K-injective predicate is the right orthogonal to acyclic complexes
in the homotopy category. Its native triangulated closure gives mapping-cone
closure and both finite-extension and kernel closure for actual degreewise-split
short complexes. No comparison with an arbitrary quasi-isomorphic complex is
used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

private lemma isKInjective_of_rightOrthogonal_isoClosure (L : CochainComplex C ℤ)
    (h : (HomotopyCategory.subcategoryAcyclic C).rightOrthogonal.isoClosure
      ((HomotopyCategory.quotient C (.up ℤ)).obj L)) : L.IsKInjective := by
  rw [isKInjective_iff_rightOrthogonal]
  rcases h with ⟨Y, hY, ⟨e⟩⟩
  exact ObjectProperty.prop_of_iso _ e.symm hY

/-- A zero complex is native K-injective. -/
lemma isKInjective_of_isZero (L : CochainComplex C ℤ) (hL : IsZero L) : L.IsKInjective where
  nonempty_homotopy_zero f _ := ⟨Homotopy.ofEq (hL.eq_of_tgt f 0)⟩

/-- The actual native mapping cone of two K-injective complexes is K-injective. -/
lemma isKInjective_mappingCone {K L : CochainComplex C ℤ}
    [K.IsKInjective] [L.IsKInjective] (f : K ⟶ L) : (mappingCone f).IsKInjective := by
  apply isKInjective_of_rightOrthogonal_isoClosure
  exact (HomotopyCategory.subcategoryAcyclic C).rightOrthogonal.ext_of_isTriangulatedClosed₃'
    (mappingCone.triangleh f) (HomotopyCategory.mappingCone_triangleh_distinguished f)
    (IsKInjective.rightOrthogonal K) (IsKInjective.rightOrthogonal L)

/-- Actual degreewise-split finite extensions preserve K-injectivity. -/
lemma isKInjective_middle_of_degreewiseSplit (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (.up ℤ) n)).Splitting)
    [S.X₁.IsKInjective] [S.X₃.IsKInjective] : S.X₂.IsKInjective := by
  apply isKInjective_of_rightOrthogonal_isoClosure
  exact (HomotopyCategory.subcategoryAcyclic C).rightOrthogonal.ext_of_isTriangulatedClosed₂'
    (trianglehOfDegreewiseSplit S σ) (trianglehOfDegreewiseSplit_distinguished S σ)
    (IsKInjective.rightOrthogonal S.X₁) (IsKInjective.rightOrthogonal S.X₃)

/-- The first term of an actual degreewise-split short complex is K-injective
when its two later terms are K-injective. -/
lemma isKInjective_first_of_degreewiseSplit (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (.up ℤ) n)).Splitting)
    [S.X₂.IsKInjective] [S.X₃.IsKInjective] : S.X₁.IsKInjective := by
  apply isKInjective_of_rightOrthogonal_isoClosure
  exact (HomotopyCategory.subcategoryAcyclic C).rightOrthogonal.ext_of_isTriangulatedClosed₁'
    (trianglehOfDegreewiseSplit S σ) (trianglehOfDegreewiseSplit_distinguished S σ)
    (IsKInjective.rightOrthogonal S.X₂) (IsKInjective.rightOrthogonal S.X₃)

end CochainComplex
