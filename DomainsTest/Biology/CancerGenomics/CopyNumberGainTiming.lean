/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CopyNumberGainTiming
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for linear-programming bounds on copy-number gain timing

Exact inversion for the single gains `3:1` (timing `(1/3, 2/3)`, `q = (7/8, 1/8)`) and `2:0`
(timing `(1/2, 1/2)`, `q = (2/3, 1/3)`); invertibility of the double gains `4:1` and `3:0`; for
`5:1`, the singular history with a segment of timings, the lead-time bound `3/8 < 1` and the
identified initiation time `1/4`; an incompatible `q` with an empty feasible set; and the
detection-conditioned likelihood of one mutation in a `3:1` region with three reads, one of them
mutant, which is `30/53` (the unconditioned mixture probability is `5/12`); the gain sequences of
`4:0`, `4:2`, `5:0` and `5:2`, whose history matrices are those of Supplementary Fig. S28 of the
source; the allele-state law of a randomly acquired mutation for `3:1`; the bound over both
histories of `5:1`; the slack-relaxed program without a cost on the slack, and its unique
optimum `(1/3, 2/3)` for `3:1` at the source's cost of `100` per unit; the number of bootstrap
replicates; the allele-state estimate for one mutation in a `2:0` region at purity `1`,
which is `(1, 0)` and not the distribution `(0, 1)` that the log-likelihood with
`Real.log 0 = 0` would favour; and the bootstrap interval for that mutation, whose single
replicate is the estimated bound `1`.
-/

public section

namespace DomainsTest.Biology.CancerGenomics.CopyNumberGainTiming

open Finset Matrix Domains.Biology.CancerGenomics.CopyNumberGainTiming HistoryMatrix
  MathlibExt.Biology.CancerGenomics.DetectionPower

/-! ### Single gains: exact inversion -/

example : gain31.stageCopies = ![2, 3] := by
  funext k
  fin_cases k <;> norm_num [stageCopies, toMatrix, gain31, Fin.sum_univ_succ]

example : gain20.stageCopies = ![1, 2] := by
  funext k
  fin_cases k <;> norm_num [stageCopies, toMatrix, gain20, Fin.sum_univ_succ]

theorem mem_timeSimplex_31 : (![1 / 3, 2 / 3] : Fin 2 → ℝ) ∈ timeSimplex 1 :=
  ⟨fun k => by fin_cases k <;> norm_num, by norm_num [Fin.sum_univ_succ]⟩

/-- A gain at one third of the timeline gives `q = (7/8, 1/8)`: `sᵀ t = 8/3`,
`A t = (7/3, 1/3)`. -/
theorem stateFreq_31 : gain31.stateFreq ![1 / 3, 2 / 3] = ![7 / 8, 1 / 8] := by
  funext j
  fin_cases j <;> norm_num [stateFreq, weightedTime, mulVec, dotProduct, stageCopies, toMatrix,
    gain31, Fin.sum_univ_succ]

/-- `3:1`: the general inversion formula recovers the timing. -/
example : gain31.identifiedTiming ![7 / 8, 1 / 8] = ![1 / 3, 2 / 3] := by
  rw [← stateFreq_31]
  exact gain31.identifiedTiming_stateFreq isUnit_det_gain31 mem_timeSimplex_31

/-- `3:1`: every timing compatible with `q = (7/8, 1/8)` is `(1/3, 2/3)`. -/
example {t : Fin 2 → ℝ} (ht : t ∈ gain31.feasible ![7 / 8, 1 / 8]) : t = ![1 / 3, 2 / 3] := by
  rw [← stateFreq_31] at ht
  obtain ⟨hs, h⟩ := gain31.mem_feasible_iff.1 ht
  exact gain31.timing_unique isUnit_det_gain31 hs mem_timeSimplex_31 h

/-- `3:1`: the closed form `t₀ = 3 q₂ / (q₁ + 2 q₂) = (3/8) / (9/8) = 1/3` for every compatible
timing. -/
example {t : Fin 2 → ℝ} (ht : t ∈ gain31.feasible ![7 / 8, 1 / 8]) : t 0 = 1 / 3 := by
  rw [initiation_gain31 ht]
  norm_num

/-- `3:1`: `1 ⬝ A⁻¹ q = (sᵀ t)⁻¹ = 3/8`. -/
example : ∑ k, (gain31.toMatrix⁻¹ *ᵥ ![7 / 8, 1 / 8]) k = 3 / 8 := by
  rw [← stateFreq_31, gain31.sum_inv_mulVec_stateFreq isUnit_det_gain31 mem_timeSimplex_31]
  norm_num [weightedTime, dotProduct, stageCopies, toMatrix, gain31, Fin.sum_univ_succ]

theorem mem_timeSimplex_20 : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ timeSimplex 1 :=
  ⟨fun k => by fin_cases k <;> norm_num, by norm_num [Fin.sum_univ_succ]⟩

/-- A copy-neutral LOH gain at mid-life gives `q = (2/3, 1/3)`: `sᵀ t = 3/2`, `A t = (1, 1/2)`. -/
theorem stateFreq_20 : gain20.stateFreq ![1 / 2, 1 / 2] = ![2 / 3, 1 / 3] := by
  funext j
  fin_cases j <;> norm_num [stateFreq, weightedTime, mulVec, dotProduct, stageCopies, toMatrix,
    gain20, Fin.sum_univ_succ]

/-- `2:0`: the general inversion formula recovers the timing. -/
example : gain20.identifiedTiming ![2 / 3, 1 / 3] = ![1 / 2, 1 / 2] := by
  rw [← stateFreq_20]
  exact gain20.identifiedTiming_stateFreq isUnit_det_gain20 mem_timeSimplex_20

/-- `2:0`: the closed form `t₀ = 2 q₂ / (q₁ + 2 q₂) = (2/3) / (4/3) = 1/2`. -/
example {t : Fin 2 → ℝ} (ht : t ∈ gain20.feasible ![2 / 3, 1 / 3]) : t 0 = 1 / 2 := by
  rw [initiation_gain20 ht]
  norm_num

/-! ### Double gains -/

example : gain41.toMatrix.det = -4 := det_gain41

example : gain30.toMatrix.det = -3 := det_gain30

/-- `4:1`: two timings with the same allele-state distribution coincide. -/
example {t t' : Fin 3 → ℝ} (ht : t ∈ timeSimplex 2) (ht' : t' ∈ timeSimplex 2)
    (h : gain41.stateFreq t = gain41.stateFreq t') : t = t' :=
  gain41.timing_unique isUnit_det_gain41 ht ht' h

/-- `3:0`: the feasible set has at most one point. -/
example (q : Fin 3 → ℝ) : gain30.feasible q ⊆ {gain30.identifiedTiming q} :=
  gain30.feasible_subset_singleton isUnit_det_gain30 q

/-! ### The state `5:1` -/

example : ¬ IsUnit gain51b.toMatrix.det := by
  rw [det_gain51b]
  exact not_isUnit_zero

example : gain51a.toMatrix.det = 5 := det_gain51a

/-- The same data are produced by the two histories. -/
example : gain51b.stateFreq ![1 / 4, 1 / 4, 1 / 4, 1 / 4] =
    gain51a.stateFreq ![1 / 4, 0, 3 / 4, 0] := by
  rw [stateFreq_gain51a, stateFreq_gain51b]

/-- Under the singular history the timings `(1/4, u, 3/4 - 2u, u)` for `u = 0, 1/4, 3/8` are all
compatible with `q51`; `u = 1/2` is not (it would make `t₂ < 0`). -/
example : ![1 / 4, 3 / 8, 0, 3 / 8] ∈ gain51b.feasible q51 := by
  rw [feasible_gain51b]
  exact ⟨3 / 8, ⟨by norm_num, le_rfl⟩, by funext k; fin_cases k <;> norm_num⟩

example : ![1 / 4, 1 / 2, -1 / 4, 1 / 2] ∉ gain51b.feasible q51 := fun h =>
  absurd (h.1.1 2) (by norm_num)

/-- The timing is not identified under the singular history. -/
example : ∃ t ∈ gain51b.feasible q51, ∃ t' ∈ gain51b.feasible q51, t ≠ t' :=
  ⟨_, not_identified_gain51b.1, _, not_identified_gain51b.2.1, not_identified_gain51b.2.2⟩

/-- The lead-time bound `3/8` is strictly below the trivial bound `1` and above the lead time
`1/4` of the timing that produced the data. -/
example : (1 : ℝ) / 4 < gain51b.leadBound q51 ∧ gain51b.leadBound q51 < 1 := by
  rw [leadBound_gain51b]
  norm_num

/-- Every timing compatible with `q51` under the singular history has lead time `≤ 3/8`. -/
example {t : Fin 4 → ℝ} (ht : t ∈ gain51b.feasible q51) : t 3 ≤ 3 / 8 := by
  have h := gain51b.le_leadBound ht
  rwa [leadBound_gain51b] at h

example : gain51b.initiationBound q51 = 1 / 4 := initiationBound_gain51b

/-- The bound over both histories of `5:1` is `3/8 < 1`, and it bounds the timings of both. -/
example : familyStageBound univ univ_nonempty gain51 q51 (Fin.last 3) < 1 := by
  rw [familyLeadBound_gain51]
  norm_num

example {a : Fin 2} {t : Fin 4 → ℝ} (ht : t ∈ (gain51 a).feasible q51) : t 3 ≤ 3 / 8 := by
  have h := le_familyStageBound univ_nonempty (mem_univ a) ht (Fin.last 3)
  rwa [familyLeadBound_gain51] at h

/-! ### An incompatible distribution -/

/-- A vector that does not sum to one is produced by no timing, and the bound is then `0`. -/
example : gain31.feasible ![0, 0] = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ht
  have h := gain31.sum_eq_one_of_mem_feasible ht
  norm_num [Fin.sum_univ_succ] at h

example : gain31.leadBound ![0, 0] = 0 := by
  refine gain31.stageBound_of_feasible_eq_empty ?_ _
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ht
  have h := gain31.sum_eq_one_of_mem_feasible ht
  norm_num [Fin.sum_univ_succ] at h

/-! ### The detection-conditioned likelihood

A `3:1` region has allele states `1/3` and `2/3`. Take `q = (7/8, 1/8)` and a mutation covered by
three reads. Then `P(m = 1) = (4/9)(7/8) + (2/9)(1/8) = 5/12`, `P(m = 2) = 1/4`,
`P(m = 3) = 5/72`, and the detection probability is `1 - (8/27)(7/8) - (1/27)(1/8) = 53/72`. -/

theorem alleleState_31 : alleleState 3 1 = ![1 / 3, 2 / 3] := by
  funext j
  fin_cases j <;> norm_num [alleleState]

example : readPmf (alleleState 3 1) ![7 / 8, 1 / 8] 3 1 = 5 / 12 := by
  rw [alleleState_31]
  norm_num [readPmf, binomPmf, Fin.sum_univ_succ, Nat.choose]

example : detectionProb (alleleState 3 1) ![7 / 8, 1 / 8] 3 = 53 / 72 := by
  rw [alleleState_31]
  norm_num [detectionProb, Fin.sum_univ_succ]

theorem detectedPmf_31 (m : ℕ) (hm : m ∈ Icc 1 3) :
    detectedPmf (alleleState 3 1) ![7 / 8, 1 / 8] 3 m = ![30 / 53, 18 / 53, 5 / 53] ⟨m - 1, by
      simp only [mem_Icc] at hm; omega⟩ := by
  simp only [mem_Icc] at hm
  obtain ⟨h1, h3⟩ := hm
  rw [alleleState_31]
  interval_cases m <;>
    norm_num [detectedPmf, readPmf, detectionProb, binomPmf, Fin.sum_univ_succ, Nat.choose]

/-- The conditioned probabilities `30/53`, `18/53`, `5/53` sum to one. -/
example : ∑ m ∈ Icc 1 3, detectedPmf (alleleState 3 1) ![7 / 8, 1 / 8] 3 m = 1 :=
  sum_detectedPmf_alleleState (fun j => by fin_cases j <;> norm_num)
    (by norm_num [Fin.sum_univ_succ]) (by norm_num)

/-- **Eq. (3)** for that single mutation: the log-likelihood is `log (30/53)`, not the
unconditioned `log (5/12)`. -/
example : alleleStateLogLikelihood 3 1 ![7 / 8, 1 / 8] ![3] ![1] = Real.log (30 / 53) := by
  simp only [alleleStateLogLikelihood, detectionLogLikelihood_eq, Fin.sum_univ_one]
  rw [show (![3] : Fin 1 → ℕ) 0 = 3 from rfl, show (![1] : Fin 1 → ℕ) 0 = 1 from rfl,
    detectedPmf_31 1 (by simp)]
  rfl

example : (30 : ℝ) / 53 ≠ 5 / 12 := by norm_num

/-- The log-likelihood of observed read counts is at most `0`. -/
example : alleleStateLogLikelihood 3 1 ![7 / 8, 1 / 8] ![3, 5] ![1, 5] ≤ 0 :=
  alleleStateLogLikelihood_nonpos (fun j => by fin_cases j <;> norm_num)
    (by norm_num [Fin.sum_univ_succ]) fun i => by fin_cases i <;> simp

/-! ### Gain sequences

The gain sequences reaching `4:0`, `4:2`, `5:0` and `5:2` have exactly the history matrices of
Supplementary Fig. S28 of the source (two, one, four and two); the single gain `3:1` gives the
allele-state law `(7/8, 1/8)` at the timing `(1/3, 2/3)`; the bound over both histories of `5:1`
is `3/8`. -/

example : (∀ g : GainSequence 1 3, g.Reaches 4 0 →
      (∀ j k, g.copies 4 j k = (![![0, 1, 2, 4], ![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]] :
        Fin 4 → Fin 4 → ℕ) j k) ∨
      (∀ j k, g.copies 4 j k = (![![0, 0, 2, 4], ![0, 2, 1, 0], ![0, 0, 0, 0], ![1, 0, 0, 0]] :
        Fin 4 → Fin 4 → ℕ) j k)) ∧
    (∃ g : GainSequence 1 3, g.Reaches 4 0 ∧
      ∀ j k, g.copies 4 j k = (![![0, 1, 2, 4], ![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]] :
        Fin 4 → Fin 4 → ℕ) j k) ∧
    ∃ g : GainSequence 1 3, g.Reaches 4 0 ∧
      ∀ j k, g.copies 4 j k = (![![0, 0, 2, 4], ![0, 2, 1, 0], ![0, 0, 0, 0], ![1, 0, 0, 0]] :
        Fin 4 → Fin 4 → ℕ) j k := by
  decide

example : (∀ g : GainSequence 2 2, g.Reaches 4 2 →
      ∀ j k, g.copies 2 j k = (![![0, 2, 4], ![2, 1, 0]] : Fin 2 → Fin 3 → ℕ) j k) ∧
    ∃ g : GainSequence 2 2, g.Reaches 4 2 := by
  decide

/-- The four history matrices of `5:0` in Supplementary Fig. S28. -/
def matrices50 : Fin 4 → Fin 5 → Fin 5 → ℕ :=
  ![![![0, 1, 2, 3, 5], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0]],
    ![![0, 1, 1, 3, 5], ![0, 0, 2, 1, 0], ![0, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0]],
    ![![0, 0, 2, 3, 5], ![0, 1, 0, 1, 0], ![0, 1, 1, 0, 0], ![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0]],
    ![![0, 0, 1, 3, 5], ![0, 1, 2, 1, 0], ![0, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0]]]

/-- The gain sequences reaching `5:0` have exactly the four history matrices of `matrices50`. -/
example : (∀ g : GainSequence 1 4, g.Reaches 5 0 →
      ∃ a, ∀ j k, g.copies 5 j k = matrices50 a j k) ∧
    ∀ a, ∃ g : GainSequence 1 4, g.Reaches 5 0 ∧ ∀ j k, g.copies 5 j k = matrices50 a j k := by
  decide

example : (∀ g : GainSequence 2 3, g.Reaches 5 2 →
      (∀ j k, g.copies 3 j k = (![![0, 2, 3, 5], ![1, 0, 1, 0], ![1, 1, 0, 0]] :
        Fin 3 → Fin 4 → ℕ) j k) ∨
      (∀ j k, g.copies 3 j k = (![![0, 1, 3, 5], ![1, 2, 1, 0], ![1, 0, 0, 0]] :
        Fin 3 → Fin 4 → ℕ) j k)) ∧
    (∃ g : GainSequence 2 3, g.Reaches 5 2 ∧
      ∀ j k, g.copies 3 j k = (![![0, 2, 3, 5], ![1, 0, 1, 0], ![1, 1, 0, 0]] :
        Fin 3 → Fin 4 → ℕ) j k) ∧
    ∃ g : GainSequence 2 3, g.Reaches 5 2 ∧
      ∀ j k, g.copies 3 j k = (![![0, 1, 3, 5], ![1, 2, 1, 0], ![1, 0, 0, 0]] :
        Fin 3 → Fin 4 → ℕ) j k := by
  decide

/-- The gain sequence of `3:1`: its one gain duplicates the major copy. -/
def gain31Sequence : GainSequence 2 1 := ⟨fun _ => ⟨0, by omega⟩⟩

example : gain31Sequence.Reaches 3 1 := by decide

/-- Under a constant mutation rate per copy and the timing `(1/3, 2/3)`, a randomly acquired
clonal mutation of `3:1` ends on one copy with probability `7/8` and on two with `1/8`, the
allele-state distribution `gain31.stateFreq ![1/3, 2/3]` of `stateFreq_31`. -/
example : gain31Sequence.mutationStateProb 2 ![1 / 3, 2 / 3] = ![7 / 8, 1 / 8] := by
  have h00 : gain31Sequence.descendants 0 0 = 2 := by decide
  have h01 : gain31Sequence.descendants 0 1 = 1 := by decide
  have h10 : gain31Sequence.descendants 1 0 = 1 := by decide
  have h11 : gain31Sequence.descendants 1 1 = 1 := by decide
  have h12 : gain31Sequence.descendants 1 2 = 1 := by decide
  funext j
  fin_cases j <;>
    simp [GainSequence.mutationStateProb, Fin.sum_univ_two, sum_range_succ, h00, h01, h10, h11,
      h12] <;> norm_num

/-- The bound over the two histories of `5:1` on the lead time is `3/8`. -/
example : historyStageBound 5 1 2 3 q51 (Fin.last 3) = 3 / 8 := by
  rw [historyStageBound, historyMatrices_51, Set.image_pair]
  change sSup {gain51a.leadBound q51, gain51b.leadBound q51} = 3 / 8
  rw [leadBound_gain51a, leadBound_gain51b, csSup_pair]
  norm_num

/-- Without a cost on the slack variables, the slack-relaxed linear program ignores the data:
the timing `(0, 1)` of `3:1` is optimal for `max t₁` whatever `q`. -/
example (q : Fin 2 → ℝ) : gain31.IsSlackOptimum (fun _ => 0) q 1 ![0, 1] := by
  refine ⟨⟨fun k => by fin_cases k <;> norm_num, by simp [Fin.sum_univ_succ]⟩, fun u hu => ?_⟩
  have := (timeSimplex_subset_pi hu 1 (Set.mem_univ _)).2
  simpa using this

/-- For `3:1` and `q = (7/8, 1/8)`, the residual `(A - q sᵀ) t` at a timing `t` on the simplex is
`(9/8 (t₁ - 2/3), -9/8 (t₁ - 2/3))`, so its cost at `100` per unit of slack is
`225 |t₁ - 2/3|`. -/
theorem slackCost_gain31 {t : Fin 2 → ℝ} (ht : t ∈ timeSimplex 1) :
    slackCost 100 (gain31.slack ![7 / 8, 1 / 8] t) = 225 * |t 1 - 2 / 3| := by
  have hsum : t 0 + t 1 = 1 := by simpa [Fin.sum_univ_two] using ht.2
  have h0 : gain31.slack ![7 / 8, 1 / 8] t 0 = 9 / 8 * (t 1 - 2 / 3) := by
    norm_num [slack, mulVec, dotProduct, Fin.sum_univ_succ, toMatrix, gain31, stageCopies,
      vecMulVec]
    linarith
  have h1 : gain31.slack ![7 / 8, 1 / 8] t 1 = -(9 / 8 * (t 1 - 2 / 3)) := by
    norm_num [slack, mulVec, dotProduct, Fin.sum_univ_succ, toMatrix, gain31, stageCopies,
      vecMulVec]
    linarith
  rw [slackCost, Fin.sum_univ_two, h0, h1, abs_neg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
  ring

/-- **At the source's slack cost, the slack-relaxed program of `3:1` recovers the exact timing.**
For `q = (7/8, 1/8)`, the unique optimum of `max t₁` at `100` per unit of slack is `(1/3, 2/3)`,
the timing that produces `q` (`stateFreq_31`): moving `t₁` by `ε` gains `ε` and costs `225 |ε|`. -/
example (t : Fin 2 → ℝ) :
    gain31.IsSlackOptimum (slackCost 100) ![7 / 8, 1 / 8] 1 t ↔ t = ![1 / 3, 2 / 3] := by
  have hstar : (![1 / 3, 2 / 3] : Fin 2 → ℝ) ∈ timeSimplex 1 := mem_timeSimplex_31
  constructor
  · rintro ⟨ht, hmax⟩
    have h := hmax _ hstar
    rw [slackCost_gain31 hstar, slackCost_gain31 ht] at h
    have hsum : t 0 + t 1 = 1 := by simpa [Fin.sum_univ_two] using ht.2
    have h1 : t 1 = 2 / 3 := by
      norm_num at h
      rcases le_total (t 1) (2 / 3) with hle | hle
      · rw [abs_of_nonpos (by linarith)] at h
        linarith
      · rw [abs_of_nonneg (by linarith)] at h
        linarith
    funext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linarith
    · simpa using h1
  · rintro rfl
    refine ⟨hstar, fun u hu => ?_⟩
    rw [slackCost_gain31 hu, slackCost_gain31 hstar]
    norm_num
    rcases le_total (u 1) (2 / 3) with hle | hle
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith

/-- The bootstrap has `M ^ M` replicates. -/
example {α : Type*} {M : ℕ} (x : Fin M → α) (T : (Fin M → α) → ℝ) :
    Multiset.card (bootstrapReplicates x T) = M ^ M := by
  simp [bootstrapReplicates]

/-! ### The allele-state estimate

For `2:0` (allele states `1/2` and `1`) at purity `1`, where the read success probabilities are
the allele states, and one mutation with `5` mutant reads out of `10`, the maximum-likelihood
distribution is `(1, 0)`, with likelihood `252/1023 = 84/341`. The
distribution `(0, 1)`, under which `5` mutant reads out of `10` have probability `0`, is no
estimate, although Lean's `Real.log 0 = 0` gives it log-likelihood `0`, above `log (84/341)`. -/

theorem alleleState_20 : alleleState 2 0 = ![1 / 2, 1] := by
  funext j
  fin_cases j <;> norm_num [alleleState]

theorem detectedPmf_20 (q : Fin 2 → ℝ) :
    detectedPmf (alleleState 2 0) q 10 5 = 252 / 1024 * q 0 / (1 - q 0 / 1024) := by
  rw [alleleState_20]
  norm_num [detectedPmf, readPmf, detectionProb, binomPmf, Fin.sum_univ_succ, Nat.choose]
  ring_nf

theorem isAlleleStateEstimate_20 :
    IsAlleleStateEstimate 2 0 (fun _ => alleleState 2 0) ![10] ![5] ![1, 0] := by
  refine ⟨⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]⟩,
    fun q' hq0 hq => ?_⟩
  simp only [Fin.prod_univ_one, Matrix.cons_val_fin_one, detectedPmf_20]
  have h1 : q' 0 ≤ 1 := by
    have := hq0 1
    rw [Fin.sum_univ_two] at hq
    linarith
  have h0 := hq0 0
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  norm_num
  nlinarith

example : ¬ IsAlleleStateEstimate 2 0 (fun _ => alleleState 2 0) ![10] ![5] ![0, 1] := by
  rintro ⟨-, h⟩
  have := h ![1, 0] (fun j => by fin_cases j <;> norm_num) (by simp [Fin.sum_univ_two])
  simp only [Fin.prod_univ_one, Matrix.cons_val_fin_one, detectedPmf_20] at this
  norm_num at this

example : alleleStateLogLikelihood 2 0 ![0, 1] ![10] ![5] = 0 ∧
    alleleStateLogLikelihood 2 0 ![1, 0] ![10] ![5] = Real.log (84 / 341) := by
  simp only [alleleStateLogLikelihood, detectionLogLikelihood_eq, Fin.sum_univ_one,
    Matrix.cons_val_fin_one, detectedPmf_20]
  norm_num

/-- For `2:0` and `q = (1, 0)`, the residual `(A - q sᵀ) t` at a timing `t` on the simplex is
`(-t₀, t₀)`, so its cost at `100` per unit of slack is `200 t₀`. -/
theorem slackCost_gain20 {t : Fin 2 → ℝ} (ht : t ∈ timeSimplex 1) :
    slackCost 100 (gain20.slack ![1, 0] t) = 200 * t 0 := by
  have h0 : gain20.slack ![1, 0] t 0 = -t 0 := by
    norm_num [slack, mulVec, dotProduct, Fin.sum_univ_succ, toMatrix, gain20, stageCopies,
      vecMulVec]
  have h1 : gain20.slack ![1, 0] t 1 = t 0 := by
    norm_num [slack, mulVec, dotProduct, Fin.sum_univ_succ, toMatrix, gain20, stageCopies,
      vecMulVec]
  rw [slackCost, Fin.sum_univ_two, h0, h1, abs_neg, abs_of_nonneg (ht.1 0)]
  ring

/-- **A bootstrap interval for one mutation in a `2:0` region at purity `1`**, with `5` mutant
reads out of `10`. Every resample is the data itself, whose estimate is `q = (1, 0)`. At the
source's slack cost the slack of `2:0` costs `200 t₀`, so the unique optimum of `max t₁` is
`(0, 1)`, and the estimated bound on the stage fraction after the gain is `1`. The bootstrap
replicates are the single value `1`, so the interval is the one the rule assigns to `{1}`. -/
example (ci : Multiset ℝ → Set ℝ) :
    IsBootstrapInterval 2 0 1 1 1 ci ![(alleleState 2 0, 10, 5)] (ci {1}) := by
  have hmem : (![0, 1] : Fin 2 → ℝ) ∈ timeSimplex 1 :=
    ⟨fun k => by fin_cases k <;> norm_num, by simp [Fin.sum_univ_succ]⟩
  refine ⟨fun _ => 1, fun ω => ⟨![1, 0], ?_, fun _ => ![0, 1], ?_, ?_⟩, ?_⟩
  · convert isAlleleStateEstimate_20 using 1 <;> funext i <;> fin_cases i <;> simp
  · intro H hH
    rw [historyMatrices_20, Set.mem_singleton_iff] at hH
    subst hH
    refine ⟨hmem, fun u hu => ?_⟩
    rw [slackCost_gain20 hu, slackCost_gain20 hmem]
    have hsum : u 0 + u 1 = 1 := by simpa [Fin.sum_univ_two] using hu.2
    norm_num
    linarith [hu.1 0]
  · rw [historyMatrices_20, Set.image_singleton]
    simp
  · congr 1

end DomainsTest.Biology.CancerGenomics.CopyNumberGainTiming
