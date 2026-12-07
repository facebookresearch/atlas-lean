/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.Bicomplex
public import MathlibExt.Algebra.Homology.CartanEilenberg.RowSplittings
public import MathlibExt.Algebra.Homology.HomologicalComplex.Splitting

/-!
# Splittings of the original-direction Cartan–Eilenberg rows

The row differential factors through the boundary-resolution term as an
epimorphism followed by two monomorphisms. The two horseshoe splittings
provide the corresponding section and retractions. Their composite is a
generalized inverse of the differential.

Thus every original-direction row of the Cartan–Eilenberg bicomplex is
split, including the row boundary at degree zero. An additive coefficient
functor consequently preserves homology in this direction.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.CartanEilenbergResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
  {L : ChainComplex C ℕ} (P : CartanEilenbergResolution L)

/-- The three horseshoe component maps forming the row differential. -/
lemma row_differential_factor (a j : ℕ) :
    (P.bicomplex.X a).d (j + 1) j =
      (P.termComponentShortComplex a (j + 1)).g ≫
        (P.cyclesComponentShortComplex a j).f ≫
        (P.termComponentShortComplex a j).f := by
  rw [P.bicomplex_d₂ a j]
  rfl

/-- The section and the two retractions in reverse factor order. -/
def rowDifferentialInverse (a j : ℕ) :
    (P.bicomplex.X a).X j ⟶ (P.bicomplex.X a).X (j + 1) :=
  (P.termComponentSplitting a j).r ≫
    (P.cyclesComponentSplitting a j).r ≫
    (P.termComponentSplitting a (j + 1)).s

/-- The component inverse satisfies `d h d = d` by the horseshoe identities. -/
lemma rowDifferentialInverse_d_h_d (a j : ℕ) :
    (P.bicomplex.X a).d (j + 1) j ≫ rowDifferentialInverse P a j ≫
        (P.bicomplex.X a).d (j + 1) j =
      (P.bicomplex.X a).d (j + 1) j := by
  let p := (P.termComponentShortComplex a (j + 1)).g
  let i := (P.cyclesComponentShortComplex a j).f
  let k := (P.termComponentShortComplex a j).f
  let r := (P.termComponentSplitting a j).r
  let t := (P.cyclesComponentSplitting a j).r
  let s := (P.termComponentSplitting a (j + 1)).s
  have hkr : k ≫ r = 𝟙 _ := (P.termComponentSplitting a j).f_r
  have hit : i ≫ t = 𝟙 _ := (P.cyclesComponentSplitting a j).f_r
  have hsp : s ≫ p = 𝟙 _ := (P.termComponentSplitting a (j + 1)).s_g
  rw [P.row_differential_factor a j]
  change (p ≫ i ≫ k) ≫ (r ≫ t ≫ s) ≫ (p ≫ i ≫ k) = p ≫ i ≫ k
  calc
    _ = p ≫ i ≫ (k ≫ r) ≫ t ≫ (s ≫ p) ≫ i ≫ k := by
      simp only [Category.assoc]
    _ = p ≫ i ≫ t ≫ i ≫ k := by
      rw [hkr, hsp, Category.id_comp, Category.id_comp]
    _ = p ≫ (i ≫ t) ≫ i ≫ k := by simp only [Category.assoc]
    _ = p ≫ i ≫ k := by rw [hit, Category.id_comp]

/-- The entire row splitting with component targets transported by typed
degree equalities. -/
def rowComplexSplitting (a : ℕ) : Splitting (P.bicomplex.X a) where
  hom i j := if h : i + 1 = j then
      rowDifferentialInverse P a i ≫ eqToHom (congrArg (P.bicomplex.X a).X h)
    else 0
  zero i j h := by
    change ¬ (i + 1 = j) at h
    exact dif_neg h
  d_h_d i j := by
    by_cases h : j + 1 = i
    · subst i
      change (P.bicomplex.X a).d (j + 1) j ≫
          (if h : j + 1 = j + 1 then rowDifferentialInverse P a j ≫
            eqToHom (congrArg (P.bicomplex.X a).X h) else 0) ≫
          (P.bicomplex.X a).d (j + 1) j = _
      rw [dif_pos rfl, eqToHom_refl, Category.comp_id]
      exact rowDifferentialInverse_d_h_d P a j
    · rw [(P.bicomplex.X a).shape i j h]
      exact zero_comp _

end HomologicalComplex.CartanEilenbergResolution
