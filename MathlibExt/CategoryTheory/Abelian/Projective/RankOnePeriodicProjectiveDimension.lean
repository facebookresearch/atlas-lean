/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicYonedaPowers
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Infinite projective dimension from original periodic resolution maps

A nontrivial quotient with the given rank-one native periodic resolution
has nonzero powers of its actual Yoneda unit. Each finite native
projective-dimension bound would kill one of those constructed powers.
Thus the original quotient has projective dimension top, with no Ext
nonvanishing or dimension outcome supplied as a hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w u

namespace CategoryTheory.ProjectiveResolution.RankOnePeriodic

variable {R : Type u} [CommRing R]
variable [HasExt.{w} (ModuleCat.{u} R)]
variable {A : ModuleCat.{u} R} [Nontrivial A] (P : ProjectiveResolution A)
variable (a : R) (e : ∀ n : ℕ, P.complex.X n ≅ regular R)
variable (he : ∀ n : ℕ, P.complex.d (n + 1) n ≫ (e n).hom =
  (e (n + 1)).hom ≫ scalarMap a)

/-- No finite native bound is compatible with the constructed original Yoneda power. -/
theorem not_hasProjectiveDimensionLE (n : ℕ) : ¬ HasProjectiveDimensionLE A n := by
  intro h
  letI := h
  apply yonedaPower_succ_ne_zero P a e he n
  exact Ext.eq_zero_of_hasProjectiveDimensionLT
    (yonedaPower P a e he (n + 1)) (n + 1) (le_refl _)

/-- The original nontrivial quotient has infinite projective dimension. -/
theorem projectiveDimension_eq_top : projectiveDimension A = ⊤ := by
  by_contra h
  obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff A).1 h
  exact not_hasProjectiveDimensionLE P a e he n hn

end CategoryTheory.ProjectiveResolution.RankOnePeriodic
