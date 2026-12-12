/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.GraphFiltrationDefs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sym
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Kolmogorov–Smirnov distance between Betti curves

`WantedExt.Biology.KolmogorovSmirnovBettiWanted.ksLevels` samples zero and both graphs' edge
weights. `WantedExt.Biology.KolmogorovSmirnovBettiWanted.ksDiff` is the absolute Betti-number
difference, `WantedExt.Biology.KolmogorovSmirnovBettiWanted.ksValues` collects its sampled
values, and `WantedExt.Biology.KolmogorovSmirnovBettiWanted.ksDistance` takes its supremum
over nonnegative thresholds.

## Main results

`WantedExt.Biology.KolmogorovSmirnovBettiWanted.kolmogorov_smirnov_betti_distance` proves that
for positive, pairwise distinct off-diagonal weights on a finite nonempty vertex type and
`j ≤ 1`, the distance equals the sampled maximum and is attained. Every nonnegative threshold
has the same two binary networks as the greatest sampled level at or below it.

Source: M. K. Chung, H. Lee, A. DiChristofano, H. Ombao and V. Solo,
“Exact topological inference of the resting-state brain networks in twins”,
Network Neuroscience 3(3) (2019), 674–694, section “Kolmogorov–Smirnov distance”.
https://doi.org/10.1162/netn_a_00091
-/

@[expose] public section

namespace WantedExt.Biology.KolmogorovSmirnovBettiWanted

open WantedExt.Biology.GraphFiltrationWanted

/-- The finite sample set `W`: `0` together with every off-diagonal weight of `w₁` and `w₂`. -/
noncomputable def ksLevels {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ w₂ : Sym2 V → ℝ) : Finset ℝ := by
  classical
  exact
    insert 0
      ((Finset.univ.filter (fun e : Sym2 V => ¬e.IsDiag)).image w₁ ∪
        (Finset.univ.filter (fun e : Sym2 V => ¬e.IsDiag)).image w₂)

/-- Absolute difference of the degree-`j` Betti numbers of the two binary networks at `t`. -/
noncomputable def ksDiff {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ w₂ : Sym2 V → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  |(bettiCurve w₁ j t : ℝ) - bettiCurve w₂ j t|

/-- The finitely many absolute Betti-number differences over the sample set `W`. -/
noncomputable def ksValues {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ w₂ : Sym2 V → ℝ) (j : ℕ) : Finset ℝ := by
  classical
  exact (ksLevels w₁ w₂).image (ksDiff w₁ w₂ j)

/-- The Kolmogorov–Smirnov distance between the degree-`j` Betti curves: the supremum over
thresholds `ε ≥ 0` of the absolute difference of the Betti numbers. -/
noncomputable def ksDistance {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ w₂ : Sym2 V → ℝ) (j : ℕ) : ℝ :=
  sSup (ksDiff w₁ w₂ j '' Set.Ici 0)

private theorem binaryNetwork_eq_of_gap {V : Type*} (w : Sym2 V → ℝ)
    (t ε : ℝ) (htε : t ≤ ε)
    (hgap : ∀ e : Sym2 V, ¬e.IsDiag → w e ≤ ε → w e ≤ t) :
    binaryNetwork w t = binaryNetwork w ε := by
  ext x y
  simp only [binaryNetwork, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hxy⟩
    refine ⟨lt_of_not_ge ?_, hxy⟩
    intro hwe
    exact (not_le_of_gt h) (hgap _ (by simpa using hxy) hwe)
  · rintro ⟨h, hxy⟩
    exact ⟨htε.trans_lt h, hxy⟩

private theorem exists_sample {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ w₂ : Sym2 V → ℝ) (j : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ t ∈ ksLevels w₁ w₂, ksDiff w₁ w₂ j t = ksDiff w₁ w₂ j ε := by
  classical
  let s := (ksLevels w₁ w₂).filter (fun t => t ≤ ε)
  have hs : s.Nonempty := ⟨0, by simp [s, ksLevels, hε]⟩
  let t := s.max' hs
  have ht : t ∈ s := Finset.max'_mem _ _
  have htW := (Finset.mem_filter.mp ht).1
  have htε := (Finset.mem_filter.mp ht).2
  have hgap (w : Sym2 V → ℝ)
      (hw : ∀ e : Sym2 V, ¬e.IsDiag → w e ∈ ksLevels w₁ w₂) :
      binaryNetwork w t = binaryNetwork w ε := by
    apply binaryNetwork_eq_of_gap w t ε htε
    intro e he hwe
    exact Finset.le_max' s _ (Finset.mem_filter.mpr ⟨hw e he, hwe⟩)
  have h₁ : binaryNetwork w₁ t = binaryNetwork w₁ ε := by
    apply hgap
    intro e he
    simp only [ksLevels, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨e, by simp [he], rfl⟩))
  have h₂ : binaryNetwork w₂ t = binaryNetwork w₂ ε := by
    apply hgap
    intro e he
    simp only [ksLevels, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨e, by simp [he], rfl⟩))
  exact ⟨t, htW, by simp only [ksDiff, bettiCurve, h₁, h₂]⟩

private theorem levels_nonnegative {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ w₂ : Sym2 V → ℝ)
    (hpositive₁ : ∀ e : Sym2 V, ¬e.IsDiag → 0 < w₁ e)
    (hpositive₂ : ∀ e : Sym2 V, ¬e.IsDiag → 0 < w₂ e)
    (t : ℝ) (ht : t ∈ ksLevels w₁ w₂) : 0 ≤ t := by
  classical
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact le_rfl
  · rcases Finset.mem_union.mp ht with ht | ht
    · rcases Finset.mem_image.mp ht with ⟨e, he, rfl⟩
      exact (hpositive₁ e (Finset.mem_filter.mp he).2).le
    · rcases Finset.mem_image.mp ht with ⟨e, he, rfl⟩
      exact (hpositive₂ e (Finset.mem_filter.mp he).2).le

private theorem range_eq_values {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ w₂ : Sym2 V → ℝ)
    (hpositive₁ : ∀ e : Sym2 V, ¬e.IsDiag → 0 < w₁ e)
    (hpositive₂ : ∀ e : Sym2 V, ¬e.IsDiag → 0 < w₂ e) (j : ℕ) :
    ksDiff w₁ w₂ j '' Set.Ici 0 = (ksValues w₁ w₂ j : Set ℝ) := by
  classical
  ext r
  constructor
  · rintro ⟨ε, hε, rfl⟩
    obtain ⟨t, ht, heq⟩ := exists_sample w₁ w₂ j ε hε
    exact Finset.mem_image.mpr ⟨t, ht, heq⟩
  · intro hr
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨t, levels_nonnegative w₁ w₂ hpositive₁ hpositive₂ t ht, rfl⟩

/-- **Kolmogorov–Smirnov distance between Betti curves of two graph filtrations.** For two
weightings `w₁`, `w₂` with pairwise distinct positive off-diagonal weights on the same finite
nonempty vertex type, and `j ∈ {0, 1}`, the Kolmogorov–Smirnov distance `D_KS` between the
degree-`j` Betti curves equals the maximum of the absolute Betti-number difference over the
finite set `W` of `0` and all edge weights of both graphs, so the supremum is attained.

Source: M. K. Chung, H. Lee, A. DiChristofano, H. Ombao and V. Solo,
“Exact topological inference of the resting-state brain networks in twins”,
Network Neuroscience 3(3) (2019), 674–694, section “Kolmogorov–Smirnov distance”.
https://doi.org/10.1162/netn_a_00091 -/
public theorem kolmogorov_smirnov_betti_distance {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] (w₁ w₂ : Sym2 V → ℝ)
    (hpositive₁ : ∀ e : Sym2 V, ¬e.IsDiag → 0 < w₁ e)
    (hpositive₂ : ∀ e : Sym2 V, ¬e.IsDiag → 0 < w₂ e)
    (hdistinct₁ : Set.InjOn w₁ {e : Sym2 V | ¬e.IsDiag})
    (hdistinct₂ : Set.InjOn w₂ {e : Sym2 V | ¬e.IsDiag})
    (j : ℕ) (hj : j ≤ 1) :
    1 ≤ Fintype.card V ∧
    ksDistance w₁ w₂ j =
      (ksValues w₁ w₂ j).max' (Finset.image_nonempty.mpr ⟨0, by simp [ksLevels]⟩) ∧
    ∃ t ∈ ksLevels w₁ w₂, ksDistance w₁ w₂ j = ksDiff w₁ w₂ j t
    := by
  classical
  have _ := And.intro hdistinct₁ (And.intro hdistinct₂ hj)
  have hne : (ksValues w₁ w₂ j).Nonempty :=
    Finset.image_nonempty.mpr ⟨0, by simp [ksLevels]⟩
  have hmax : ksDistance w₁ w₂ j = (ksValues w₁ w₂ j).max' hne := by
    rw [ksDistance, range_eq_values w₁ w₂ hpositive₁ hpositive₂ j]
    exact hne.csSup_eq_max'
  refine ⟨Fintype.card_pos, hmax, ?_⟩
  obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp (Finset.max'_mem (ksValues w₁ w₂ j) hne)
  exact ⟨t, ht, hmax.trans heq.symm⟩

end WantedExt.Biology.KolmogorovSmirnovBettiWanted
