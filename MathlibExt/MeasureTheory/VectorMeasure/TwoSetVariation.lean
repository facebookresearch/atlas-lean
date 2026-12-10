/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Extremal subsets for a real signed measure

A Hahn cut simultaneously attains both extremal signed values in every measurable set.
Consequently the absolute values on two disjoint subsets not only approximate the total
variation: one such pair attains it.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory.SignedMeasure

variable {X : Type*} [MeasurableSpace X]

private theorem exists_cut_jordan_masses (ν : SignedMeasure X) :
    ∃ H : Set X, MeasurableSet H ∧ ∀ E : Set X, MeasurableSet E →
      ν (E ∩ H) = ν.toJordanDecomposition.posPart.real E ∧
      ν (E ∩ Hᶜ) = -ν.toJordanDecomposition.negPart.real E := by
  obtain ⟨H, hH, hp, hn, ep, en⟩ := ν.toJordanDecomposition_spec
  refine ⟨H, hH, fun E hE ↦ ?_⟩
  rw [ep, en, ν.toMeasureOfZeroLE_real_apply hp hH hE,
    ν.toMeasureOfLEZero_real_apply hn hH.compl hE, neg_neg, inter_comm E H, inter_comm E Hᶜ]
  exact ⟨rfl, rfl⟩

/-- **Maximum and minimum signed mass inside a set.** For a real signed measure $\nu$ and
measurable $E$, the signed masses $\nu(A)$ of measurable $A\subseteq E$ have greatest value
$\nu^+(E)$ and least value $-\nu^-(E)$, where $\nu^+,\nu^-$ are the Jordan measures.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, proofs of
9.23 and 9.30, pp. 267–269, https://measure.axler.net/; the simultaneous local extrema
are derived here. -/
theorem isGreatest_isLeast_subset_apply (ν : SignedMeasure X) {E : Set X} (hE : MeasurableSet E) :
    IsGreatest {r : ℝ | ∃ A ⊆ E, MeasurableSet A ∧ ν A = r}
        (ν.toJordanDecomposition.posPart.real E) ∧
      IsLeast {r : ℝ | ∃ A ⊆ E, MeasurableSet A ∧ ν A = r}
        (-ν.toJordanDecomposition.negPart.real E) := by
  obtain ⟨H, hm, h⟩ := ν.exists_cut_jordan_masses
  obtain ⟨hp, hn⟩ := h E hE
  refine ⟨⟨⟨E ∩ H, inter_subset_left, hE.inter hm, hp⟩, ?_⟩,
    ⟨⟨E ∩ Hᶜ, inter_subset_left, hE.inter hm.compl, hn⟩, ?_⟩⟩
  · rintro _ ⟨A, hAE, hA, rfl⟩
    rw [ν.apply_eq_posPart_real_sub_negPart_real hA]
    exact (sub_le_self _ measureReal_nonneg).trans (measureReal_mono hAE)
  · rintro _ ⟨A, hAE, hA, rfl⟩
    rw [ν.apply_eq_posPart_real_sub_negPart_real hA]
    linarith [measureReal_mono (μ := ν.toJordanDecomposition.negPart) hAE,
      measureReal_nonneg (μ := ν.toJordanDecomposition.posPart) (s := A)]

/-- **Two disjoint subsets attain total variation.** For a real signed measure $\nu$ and a
measurable set $E$, consider $|\nu(A)|+|\nu(B)|$ for disjoint measurable $A,B$ whose union
lies in $E$. The largest such sum is $|\nu|(E)$, with $|\nu|$ the total variation measure.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9A, 9.9, p. 259,
and §9B, proof of 9.30, p. 269, https://measure.axler.net/; 9.9 states a supremum, and
its attainment is derived here using the Jordan decomposition. -/
theorem isGreatest_twoSet_variation (ν : SignedMeasure X) {E : Set X} (hE : MeasurableSet E) :
    IsGreatest {r : ℝ≥0∞ | ∃ A B : Set X, MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧
      A ∪ B ⊆ E ∧ ‖ν A‖ₑ + ‖ν B‖ₑ = r} (ν.variation E) := by
  obtain ⟨H, hm, h⟩ := ν.exists_cut_jordan_masses
  obtain ⟨hp, hn⟩ := h E hE
  constructor
  · refine ⟨E ∩ H, E ∩ Hᶜ, hE.inter hm, hE.inter hm.compl, ?_,
      union_subset inter_subset_left inter_subset_left, ?_⟩
    · exact disjoint_compl_right.mono inter_subset_right inter_subset_right
    · rw [hp, hn, eNorm_neg, Real.eNorm_of_nonneg measureReal_nonneg,
        Real.eNorm_of_nonneg measureReal_nonneg, ← ν.totalVariation_eq_variation,
        totalVariation, add_apply]
      simp [measureReal_def]
  · rintro _ ⟨A, B, _, hB, hd, hs, rfl⟩
    calc
      _ ≤ ν.variation A + ν.variation B := add_le_add (ν.eNorm_measure_le_variation _)
        (ν.eNorm_measure_le_variation _)
      _ = ν.variation (A ∪ B) := (measure_union hd hB).symm
      _ ≤ _ := measure_mono hs

end MeasureTheory.SignedMeasure
