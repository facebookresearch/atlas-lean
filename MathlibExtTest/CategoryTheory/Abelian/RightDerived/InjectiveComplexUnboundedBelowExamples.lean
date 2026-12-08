/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveComplexCohomologyBound
meta import Lean.Elab.Tactic.Omega

/-!
# Earned upper bounds for an injective complex unbounded below

Choose a nonzero injective object I in an abelian category. The raw complex
has term I in every integer degree q≤-1, term zero above -1, and zero
differentials. It is degreewise injective and has no lower term bound.
Its upper cohomology vanishes because those actual terms are zero.
The identity functor's positive right-derived values vanish by native
injective-resolution computation, so its dimension-three and dimension-four
inputs are earned before applying the general cohomology-bound API.
-/

noncomputable section

universe uA vA

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open scoped ZeroObject

namespace InjectiveComplexUnboundedBelowExamples

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasInjectiveResolutions A]

private def rawComplex (I : A) (b : ℤ) : CochainComplex A ℤ where
  X q := if q ≤ b then I else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private lemma rawComplex_term_nonzero (I : A) (b q : ℤ)
    (hI : ¬IsZero I) (hq : q ≤ b) : ¬IsZero ((rawComplex I b).X q) := by
  intro hz
  apply hI
  change IsZero (if q ≤ b then I else 0) at hz
  simpa only [if_pos hq] using hz

private lemma rawComplex_unbounded_below (I : A) (b : ℤ) (hI : ¬IsZero I) :
    ∀ a : ℤ, ∃ q : ℤ, q < a ∧ ¬IsZero ((rawComplex I b).X q) := by
  intro a
  refine ⟨min (a - 1) b, ?_, ?_⟩
  · omega
  · exact rawComplex_term_nonzero I b _ hI (min_le_right _ _)

private instance rawComplex_injective (I : A) [Injective I] (b q : ℤ) :
    Injective ((rawComplex I b).X q) := by
  change Injective (if q ≤ b then I else 0)
  by_cases hq : q ≤ b
  · rw [if_pos hq]
    infer_instance
  · rw [if_neg hq]
    exact (isZero_zero A).injective

private lemma rawComplex_homology_above (I : A) (b q : ℤ) (hq : b < q) :
    IsZero ((rawComplex I b).homology q) := by
  have hz : IsZero ((rawComplex I b).X q) := by
    change IsZero (if q ≤ b then I else 0)
    rw [if_neg (by omega : ¬q ≤ b)]
    exact isZero_zero A
  have he : ((rawComplex I b).sc' (q - 1) q (q + 1)).Exact :=
    ShortComplex.exact_of_isZero_X₂ _ hz
  have hExact : (rawComplex I b).ExactAt q :=
    ((rawComplex I b).exactAt_iff' (q - 1) q (q + 1) (by simp) (by simp)).2 he
  exact hExact.isZero_homology

variable (I : A) [Injective I] (hI : ¬IsZero I)

private abbrev J := rawComplex I (-1)

example : ∀ a : ℤ, ∃ q : ℤ, q < a ∧ ¬IsZero ((J I).X q) :=
  rawComplex_unbounded_below I (-1) hI

example : ¬IsZero ((J I).X (-1)) :=
  rawComplex_term_nonzero I (-1) (-1) hI (by omega)

example : ∀ q : ℤ, (-1 : ℤ) < q → IsZero ((J I).homology q) := by
  intro q hq
  exact rawComplex_homology_above I (-1) q hq

example : (𝟭 A).RightDerivedVanishingAbove 3 :=
  (identity_rightDerivedVanishingAbove_zero (A := A)).mono (by omega)

example : (𝟭 A).RightDerivedVanishingAbove 4 :=
  (identity_rightDerivedVanishingAbove_zero (A := A)).mono (by omega)

example : IsZero ((((𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ)).obj (J I)).homology 3) ∧
    IsZero ((((𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ)).obj (J I)).homology 4) := by
  apply isZero_homology_three_and_four_of_dimension_three (𝟭 A) (J I)
  · intro q hq
    exact rawComplex_homology_above I (-1) q hq
  · exact (identity_rightDerivedVanishingAbove_zero (A := A)).mono (by omega)

example : IsZero ((((𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ)).obj (J I)).homology 4) := by
  apply isZero_homology_four_of_dimension_four (𝟭 A) (J I)
  · intro q hq
    exact rawComplex_homology_above I (-1) q hq
  · exact (identity_rightDerivedVanishingAbove_zero (A := A)).mono (by omega)

example : ¬((-1 : ℤ) + (4 : ℤ) < 3) :=
  degree_three_not_above_neg_one_plus_four

end InjectiveComplexUnboundedBelowExamples
