/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.AlignmentScorePhaseTransitionLogRegime
-- The bound `S_t ≤ t` on the global score.
import all Domains.Biology.ComputationalBiology.AlignmentScorePhaseTransitionTendstoGlobalScoreDiv
-- The fair binary letters and their independence proof.
import all DomainsTest.Biology.ComputationalBiology.AlignmentScorePhaseTransitionTendstoGlobalScoreDiv
import Mathlib.Tactic.NormNum

/-!
# Local scores, rates and the logarithmic regime on concrete letters

The examples evaluate `localScore` on words of length at most `1`, with mismatch penalty `2` and
deletion penalty `1`: it is `0` for `n = 0` (the empty supremum), `1` for two equal letters, and
`-2` for two unequal letters, below the score `0` of two empty words. They check that `rate`
vanishes for a threshold `q > 1`, where every probability `P(S_k ≥ q k)` is `0` and
`Real.log 0 = 0`, and apply `tendsto_prob_localScore_log_window` to independent letters with
equal probabilities of `0` and `1`, for any penalties with a negative growth constant.

Sources: R. Arratia and M. S. Waterman, "A phase transition for the score in matching random
sequences allowing deletions", Annals of Applied Probability 4 (1994) 200–225,
doi:10.1214/aoap/1177005208, Lemma 2 and equations (7)–(9) (pp. 205–206).
-/

namespace DomainsTest.Biology.ComputationalBiology
namespace AlignmentScorePhaseTransitionLogRegime

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)
open WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted
open AlignmentScorePhaseTransitionTendstoGlobalScoreDiv (binaryLaw binary_iid)

/-- The alignments of two one-letter words: none, or the one matching the two letters. -/
private lemma alignments_one_one :
    {A : Finset (ℕ × ℕ) | IsAlignment 1 1 A} = {∅, {(0, 0)}} := by
  ext A
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rw [← Finset.subset_singleton_iff]
    intro x hx
    obtain ⟨h1, h2⟩ := h.1 x hx
    rw [Finset.mem_singleton]
    ext <;> simp <;> omega
  · rintro (rfl | rfl) <;> simp [IsAlignment]

/-- For `n = 1` the only pair of regions is the pair of first letters. -/
private lemma windows_one :
    {c : ℕ × ℕ × ℕ × ℕ | 0 < c.2.1 ∧ c.1 + c.2.1 ≤ 1 ∧ 0 < c.2.2.2 ∧ c.2.2.1 + c.2.2.2 ≤ 1} =
      {(0, 1, 0, 1)} := by
  ext ⟨g, i, h, j⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

example (X Y : ℕ → ℕ) : localScore 2 1 X Y 0 = 0 := by
  have h : {c : ℕ × ℕ × ℕ × ℕ |
      0 < c.2.1 ∧ c.1 + c.2.1 ≤ 0 ∧ 0 < c.2.2.2 ∧ c.2.2.1 + c.2.2.2 ≤ 0} = ∅ := by
    ext ⟨g, i, h, j⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  rw [localScore, h, Set.image_empty, Real.sSup_empty]

example : localScore 2 1 (fun _ => (0 : ℕ)) (fun _ => 0) 1 = 1 := by
  rw [localScore, windows_one, Set.image_singleton, csSup_singleton]
  simp only [optScore, window, List.range_one, List.map_cons, List.map_nil, List.length_singleton,
    alignments_one_one, Set.image_insert_eq, Set.image_singleton]
  norm_num [alignScore, Finset.filter_singleton]

example : localScore 2 1 (fun _ => (0 : ℕ)) (fun _ => 1) 1 = -2 := by
  rw [localScore, windows_one, Set.image_singleton, csSup_singleton]
  simp only [optScore, window, List.range_one, List.map_cons, List.map_nil, List.length_singleton,
    alignments_one_one, Set.image_insert_eq, Set.image_singleton]
  norm_num [alignScore, Finset.filter_singleton]

/-- Above `q = 1` no global score reaches `q k`, so every term of `rate` is `-log 0 / k = 0`. -/
example : rate binaryLaw 2 1 (fun i ω => ω i) 2 = 0 := by
  have hterm (k : ℕ) : -Real.log (binaryLaw.real
      {ω | 2 * ((k : ℝ) + 1) ≤ globalScore 2 1 (fun i ω => ω i) (k + 1) ω}) / (k + 1) = 0 := by
    have hempty : {ω : ℕ ⊕ ℕ → ℕ | 2 * ((k : ℝ) + 1) ≤ globalScore 2 1 (fun i ω => ω i) (k + 1) ω} =
        ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have h := (optScore_bounds 2 1 (window (fun i => ω (Sum.inl i)) 0 (k + 1))
        (window (fun j => ω (Sum.inr j)) 0 (k + 1)) (by norm_num) (by norm_num)).2
      simp only [window, List.length_map, List.length_range] at h
      change globalScore 2 1 (fun i ω => ω i) (k + 1) ω ≤ ((k + 1 : ℕ) : ℝ) at h
      push_cast at h
      linarith
    rw [hempty, measureReal_empty, Real.log_zero, neg_zero, zero_div]
  simp only [rate, hterm, ciInf_const]

/-- The logarithmic regime for fair binary letters, for any penalties with a negative growth
constant. -/
example (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (ha : growthConst binaryLaw μ δ (fun i ω => ω i) < 0)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => binaryLaw.real {ω |
      (1 - ε) * logCoeff binaryLaw μ δ (fun i ω => ω i) <
          M μ δ (fun i ω => ω i) n ω / Real.log n ∧
        M μ δ (fun i ω => ω i) n ω / Real.log n <
          (2 + ε) * logCoeff binaryLaw μ δ (fun i ω => ω i)}) atTop (𝓝 1) :=
  tendsto_prob_localScore_log_window binaryLaw (fun i ω => ω i) binary_iid μ δ hμ hδ ha ε hε

end AlignmentScorePhaseTransitionLogRegime
end DomainsTest.Biology.ComputationalBiology
