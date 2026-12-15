/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionCommonBlocks
public import MathlibExt.Probability.Distributions.PoissonMultipleEvents

/-! # Probability of a bad cell in the coupled construction -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory PoissonStoppingLine

-- The padded split block in each cell, with a separate auxiliary draw for that cell.
noncomputable def paddedBlocksAlongSplit {Ω : Type*} {d R : ℕ}
    (N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ) (I : Ω → Fin d → ℤ) (X Z : Ω → ReactionPath d)
    (r r' : Fin R → (Fin d → ℝ) → ℝ≥0) (s : ℕ → ℝ≥0) (hs : IsPartition s)
    (m : ℕ) (w : Ω × (ℕ → Ω)) : Fin 3 × Fin R → ℝ≥0 → ℕ :=
  paddedSplitCell (hs.2.1.monotone (Nat.le_succ m)) N I X Z r r' (w.1, w.2 m)

end ProbabilityTheory.ReactionTimeChange

namespace WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory.ReactionTimeChange
open ProbabilityTheory PoissonStoppingLine

-- Independent cutoff counts for a padded split block. Keeping the actual split segment and
-- filling the unused tails gives independent Poisson counts at deterministic cutoff times.
--
-- Source: derived here by transporting the complete block law to its cutoff evaluations.
theorem IsSplitCoupling.hasLaw_paddedBlock_counts {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d R : ℕ} {I : Ω → Fin d → ℤ}
    {ζ : Fin R → Fin d → ℤ} {r r' : Fin R → (Fin d → ℝ) → ℝ≥0} {X Z : Ω → ReactionPath d}
    {N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ} (h : IsSplitCoupling d R P I ζ r r' X Z N)
    (hn : ∀ i t, Measurable (N i t)) (hr : ∀ k, Measurable (r k)) (hr' : ∀ k, Measurable (r' k))
    (s : ℕ → ℝ≥0) (hs : IsPartition s) (m : ℕ) (u : Fin 3 × Fin R → ℝ≥0) :
    let Q := P.prod (Measure.infinitePi (fun _ : ℕ ↦ P))
    let A (i : Fin 3 × Fin R) (w : Ω × (ℕ → Ω)) :=
      paddedBlocksAlongSplit N I X Z r r' s hs m w i (u i)
    iIndepFun A Q ∧ ∀ i, HasLaw (A i) (poissonMeasure (u i)) Q := by
  intro Q A
  have hW := h.hasLaw_paddedSplitCell hn hr hr' (hs.2.1.monotone (Nat.le_succ m))
  let E (w : Ω × (ℕ → Ω)) : Ω × Ω := (w.1, w.2 m)
  have hE : MeasurePreserving E Q (P.prod P) :=
    (MeasurePreserving.id P).prod (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) m)
  have hB : HasLaw (paddedBlocksAlongSplit N I X Z r r' s hs m) (driversLaw P N) Q :=
    hW.2.1.comp hE.hasLaw
  have hm : ∀ i, Measurable (fun ω t ↦ N i t ω) := fun i ↦ Measurable.of_eval (hn i)
  have hBase : HasLaw (fun ω i t ↦ N i t ω) (driversLaw P N) P :=
    h.2.2.2.1.2.2.hasLaw_pi fun i ↦ hasLaw_map (hm i).aemeasurable
  have hId := hBase.identDistrib hB
  have hmEval (i : Fin 3 × Fin R) : Measurable (fun w : Fin 3 × Fin R → ℝ≥0 → ℕ ↦ w i (u i)) :=
    (measurable_pi_apply (u i)).comp (measurable_pi_apply i)
  have hOne (i : Fin 3 × Fin R) : HasLaw (N i (u i)) (poissonMeasure (u i)) P := by
    have ha := (h.2.2.2.1.1 i).hasLaw_sub (s := 0) (t := u i) zero_le
    have hb : N i (u i) =ᵐ[P] fun ω ↦ N i (u i) ω - N i 0 ω := by
      filter_upwards [(h.2.2.2.1.1 i).ae_zero] with ω hz
      simp only [hz, Nat.sub_zero]
    simpa only [one_mul, tsub_zero] using ha.congr hb
  have hA (i : Fin 3 × Fin R) : HasLaw (A i) (poissonMeasure (u i)) Q :=
    (hId.comp (hmEval i)).hasLaw (hOne i)
  have hJoint : HasLaw (fun ω i ↦ N i (u i) ω)
      (Measure.pi fun i ↦ poissonMeasure (u i)) P :=
    (h.2.2.2.1.2.2.comp (fun i w ↦ w (u i)) fun i ↦ measurable_pi_apply (u i)).hasLaw_pi hOne
  have hOut := (hId.comp (Measurable.of_eval hmEval)).hasLaw hJoint
  exact ⟨(iIndepFun_iff_hasLaw_pi_pi hA).mpr hOut, hA⟩

end WantedExt.Biology.LocalCommonReactionPathWanted

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

-- An unbounded partition has a boundary strictly after any fixed time.
lemma exists_partition_after {s : ℕ → ℝ≥0} (hs : IsPartition s) (H : ℝ≥0) :
    ∃ m, H < s m :=
  ((hs.2.2.eventually_ge_atTop (H + 1)).mono fun _ hh ↦
    (lt_add_of_pos_right H zero_lt_one).trans_le hh).exists

-- The first partition boundary strictly beyond the given horizon.
noncomputable def partitionPrefixIndex {s : ℕ → ℝ≥0} (hs : IsPartition s) (H : ℝ≥0) : ℕ := by
  classical
  exact Nat.find (exists_partition_after hs H)

lemma lt_partitionPrefixIndex_time {s : ℕ → ℝ≥0} (hs : IsPartition s) (H : ℝ≥0) :
    H < s (partitionPrefixIndex hs H) := by
  classical
  unfold partitionPrefixIndex
  exact Nat.find_spec (exists_partition_after hs H)

lemma partition_time_le_of_lt_prefixIndex {s : ℕ → ℝ≥0} (hs : IsPartition s) (H : ℝ≥0)
    {m : ℕ} (hm : m < partitionPrefixIndex hs H) : s m ≤ H := by
  classical
  unfold partitionPrefixIndex at hm
  exact le_of_not_gt (Nat.find_min (exists_partition_after hs H) hm)

lemma partition_width_le_of_mesh_le {s : ℕ → ℝ≥0} {δ : ℝ≥0}
    (h : partitionMesh s ≤ (δ : ℝ≥0∞)) (m : ℕ) : s (m + 1) - s m ≤ δ :=
  ENNReal.coe_le_coe.mp ((le_iSup (fun m ↦ ((s (m + 1) - s m : ℝ≥0) : ℝ≥0∞)) m).trans h)

lemma partitionPrefixIndex_time_le {s : ℕ → ℝ≥0} (hs : IsPartition s) (H δ : ℝ≥0)
    (hδ : partitionMesh s ≤ (δ : ℝ≥0∞)) : s (partitionPrefixIndex hs H) ≤ H + δ := by
  have ht := lt_partitionPrefixIndex_time hs H
  cases he : partitionPrefixIndex hs H with
  | zero => rw [he, hs.1] at ht; exact (ht.not_ge zero_le).elim
  | succ m =>
    have hm := partition_time_le_of_lt_prefixIndex hs H (m := m) (by
      rw [he]
      exact Nat.lt_succ_self _)
    calc
      s (m + 1) = s m + (s (m + 1) - s m) :=
        (add_tsub_cancel_of_le (hs.2.1.monotone (Nat.le_succ _))).symm
      _ ≤ H + δ := add_le_add hm (partition_width_le_of_mesh_le hδ m)

end ProbabilityTheory.ReactionTimeChange

namespace WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory.ReactionTimeChange
open ProbabilityTheory PoissonStoppingLine

-- Probability of any two-event cell on a bounded prefix. The bad probability is at most the
-- square of the envelope intensity times the mesh bound times one enlarged horizon. No
-- independence between cells is needed for this estimate.
--
-- Source: derived here from the Poisson bound and the sum of the partition widths.
theorem IsSplitCoupling.measureReal_badPrefix_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d R : ℕ} {I : Ω → Fin d → ℤ}
    {ζ : Fin R → Fin d → ℤ} {r r' : Fin R → (Fin d → ℝ) → ℝ≥0} {X Z : Ω → ReactionPath d}
    {N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ} (h : IsSplitCoupling d R P I ζ r r' X Z N)
    (hn : ∀ i t, Measurable (N i t)) (hr : ∀ k, Measurable (r k)) (hr' : ∀ k, Measurable (r' k))
    (s : ℕ → ℝ≥0) (hs : IsPartition s) (H M δ : ℝ≥0) (hδ : partitionMesh s ≤ (δ : ℝ≥0∞)) :
    let Q := P.prod (Measure.infinitePi (fun _ : ℕ ↦ P))
    let B (j : ℕ) := {p | 2 ≤ ∑ i, paddedBlocksAlongSplit N I X Z r r' s hs j p i
      (M * (s (j + 1) - s j))}
    Q.real (⋃ j ∈ Finset.range (partitionPrefixIndex hs H), B j) ≤
      ((Fintype.card (Fin 3 × Fin R) : ℝ) * (M : ℝ)) ^ 2 * (δ : ℝ) * ((H : ℝ) + (δ : ℝ)) := by
  intro Q B
  let K := partitionPrefixIndex hs H
  let Δ (j : ℕ) := s (j + 1) - s j
  let b (j : ℕ) (_ : Fin 3 × Fin R) := M * Δ j
  let Y (j : ℕ) (i : Fin 3 × Fin R) (p : Ω × (ℕ → Ω)) :=
    paddedBlocksAlongSplit N I X Z r r' s hs j p i (b j i)
  let c : ℝ := (Fintype.card (Fin 3 × Fin R) : ℝ) * (M : ℝ)
  have hY (j : ℕ) := h.hasLaw_paddedBlock_counts hn hr hr' s hs j (b j)
  have hprob := measureReal_iUnion_sum_ge_two_le (P := Q) (Finset.range K)
    (Finset.univ : Finset (Fin 3 × Fin R)) Y b (fun j _ ↦ (hY j).1) (fun j _ i ↦ (hY j).2 i)
  have hsum : ∑ j ∈ Finset.range K, (Δ j : ℝ) = (s K : ℝ) := by
    have hh : ∑ j ∈ Finset.range K, Δ j = s K := by
      simpa only [Δ, hs.1, tsub_zero] using Finset.sum_range_tsub hs.2.1.monotone K
    exact_mod_cast hh
  have hcoef (j : ℕ) : (↑(∑ i : Fin 3 × Fin R, b j i) : ℝ) = c * (Δ j : ℝ) := by
    simp [b, c, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hCell (j : ℕ) : (c * (Δ j : ℝ)) ^ 2 ≤ (c ^ 2 * (δ : ℝ)) * (Δ j : ℝ) := by
    have hh : (Δ j : ℝ) ≤ (δ : ℝ) := NNReal.coe_le_coe.mpr (partition_width_le_of_mesh_le hδ j)
    have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg (sq_nonneg c) (NNReal.coe_nonneg (Δ j)))
    convert hh' using 1 <;> ring
  calc
    _ ≤ ∑ j ∈ Finset.range K, (c * (Δ j : ℝ)) ^ 2 := by simpa only [hcoef] using hprob
    _ ≤ ∑ j ∈ Finset.range K, (c ^ 2 * (δ : ℝ)) * (Δ j : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ hCell j
    _ = (c ^ 2 * (δ : ℝ)) * (s K : ℝ) := by rw [← Finset.mul_sum, hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast partitionPrefixIndex_time_le hs H δ hδ)
      (mul_nonneg (sq_nonneg c) (NNReal.coe_nonneg δ))

-- Almost every sample eventually has no bad cell on each bounded prefix. For a geometrically
-- decreasing mesh bound, the probabilities of two or more counts in any cell of a fixed prefix
-- are summable. The same conclusion holds simultaneously for all natural horizons and rate
-- envelopes, even though partition refinements reuse the same samples.
--
-- Source: derived here by the finite-prefix probability bound and the first Borel–Cantelli lemma.
theorem IsSplitCoupling.ae_eventually_all_good {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d R : ℕ} {I : Ω → Fin d → ℤ}
    {ζ : Fin R → Fin d → ℤ} {r r' : Fin R → (Fin d → ℝ) → ℝ≥0} {X Z : Ω → ReactionPath d}
    {N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ} (h : IsSplitCoupling d R P I ζ r r' X Z N)
    (hn : ∀ i t, Measurable (N i t)) (hr : ∀ k, Measurable (r k)) (hr' : ∀ k, Measurable (r' k))
    (s : ℕ → ℕ → ℝ≥0) (hs : ∀ n, IsPartition (s n))
    (hδ : ∀ n, partitionMesh (s n) ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
    let Q := P.prod (Measure.infinitePi (fun _ : ℕ ↦ P))
    ∀ᵐ p ∂Q, ∀ H M : ℕ, ∀ᶠ n in atTop, ∀ j < partitionPrefixIndex (hs n) H,
      ∑ i, paddedBlocksAlongSplit N I X Z r r' (s n) (hs n) j p i
        ((M : ℝ≥0) * (s n (j + 1) - s n j)) ≤ 1 := by
  intro Q
  refine ae_all_iff.mpr fun H : ℕ ↦ ae_all_iff.mpr fun M : ℕ ↦ ?_
  let B (n : ℕ) : Set (Ω × (ℕ → Ω)) := ⋃ j ∈ Finset.range (partitionPrefixIndex (hs n) H),
    {p | 2 ≤ ∑ i, paddedBlocksAlongSplit N I X Z r r' (s n) (hs n) j p i
      ((M : ℝ≥0) * (s n (j + 1) - s n j))}
  let δ (n : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ n
  have hcoe (n : ℕ) : (δ n : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) ^ n := by
    norm_num [δ, ENNReal.coe_inv]
  let C : ℝ≥0 := ((Fintype.card (Fin 3 × Fin R) : ℝ≥0) * M) ^ 2 * (H + 1)
  have hbound (n : ℕ) : Q (B n) ≤ (C : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n := by
    have h₁ := h.measureReal_badPrefix_le hn hr hr' (s n) (hs n) H M (δ n)
      (by rw [hcoe]; exact hδ n)
    have hi : δ n ≤ 1 := pow_le_one₀ (show 0 ≤ (2⁻¹ : ℝ≥0) from zero_le) (by norm_num)
    have h₁' : Q.real (B n) ≤ ((C * δ n : ℝ≥0) : ℝ) := by
      apply h₁.trans
      change ((Fintype.card (Fin 3 × Fin R) : ℝ) * (M : ℝ)) ^ 2 * (δ n : ℝ) *
        ((H : ℝ) + (δ n : ℝ)) ≤ _
      simp only [C, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_add,
        NNReal.coe_one]
      rw [mul_right_comm]
      gcongr
      exact NNReal.coe_le_coe.mpr hi
    have h₂ := ENNReal.ofReal_le_ofReal h₁'
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, hcoe] at h₂
    exact h₂
  have hsum : (∑' n, Q (B n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (by
      rw [ENNReal.inv_ne_top]
      exact ne_of_gt (tsub_pos_of_lt (by norm_num)))
  have ha : ∀ᵐ p ∂Q, p ∉ limsup B atTop := by
    apply ae_iff.mpr
    have hh : {p | ¬p ∉ limsup B atTop} = limsup B atTop := by ext; simp
    rw [hh]
    exact measure_limsup_atTop_eq_zero hsum
  filter_upwards [ha] with p hp
  rw [Filter.mem_limsup_iff_frequently_mem, not_frequently] at hp
  refine hp.mono fun n hNot j hj ↦ ?_
  by_contra! h2
  apply hNot
  have hh : p ∈ {p | 2 ≤ ∑ i, paddedBlocksAlongSplit N I X Z r r' (s n) (hs n) j p i
      ((M : ℝ≥0) * (s n (j + 1) - s n j))} := Nat.succ_le_of_lt h2
  exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_range.mpr hj, hh⟩⟩

end WantedExt.Biology.LocalCommonReactionPathWanted
