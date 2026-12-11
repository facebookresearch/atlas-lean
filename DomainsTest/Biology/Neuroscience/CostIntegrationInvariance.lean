/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.CostIntegrationInvariance
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for invariance of cost-integrated network metrics under monotone reweighting

The three-node networks `W3` (distinct weights) and `W3t` (tied top weights)
exercise the invariance under the affine reweighting `h x = 2 * x + 1` at the
lowest, middle and top cost levels, with the edge-sensitive metric `Tmem` that
detects the pair `(0, 1)`, and proportional weights `W' = c * W` with `c > 0`
inherit the invariance as a corollary. The lowest level is where the tie between
the two top-weight pairs of `W3t` is broken by `pairCode`: `thresholdEdges 3 W3t 1`
is the single pair `(0, 1)`. Under the decreasing map `h x = -x` the lowest edge
set flips to the pair `(1, 2)` and `Tmem` drops from `1` to `0`, showing that the
strict monotonicity hypothesis is needed.

Source: C. E. Ginestet, T. E. Nichols, E. T. Bullmore and A. Simmons,
"Brain network analysis: separating cost from topology using cost-integration",
PLoS ONE 6(7) (2011), e21570, https://doi.org/10.1371/journal.pone.0021570,
PMCID: PMC3145634.
-/

namespace DomainsTest.Biology.CostIntegrationInvariance

open WantedExt.Biology.CostIntegrationInvarianceWanted

private def W3 : Fin 3 → Fin 3 → ℝ := fun i j =>
  if i = j then 0
  else if i.val + j.val = 1 then 1
  else if i.val + j.val = 3 then 2
  else 3

private theorem hSymm3 : ∀ i j : Fin 3, W3 i j = W3 j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem hDiag3 : ∀ i : Fin 3, W3 i i = 0 := by
  intro i
  fin_cases i <;> rfl

private def W3t : Fin 3 → Fin 3 → ℝ := fun i j =>
  if i = j then 0 else if i.val + j.val = 3 then 1 else 2

private theorem hSymm3t : ∀ i j : Fin 3, W3t i j = W3t j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem hDiag3t : ∀ i : Fin 3, W3t i i = 0 := by
  intro i
  fin_cases i <;> rfl

private def p01 : NodePair 3 := ⟨(0, 1), by decide⟩

private def p02 : NodePair 3 := ⟨(0, 2), by decide⟩

private def p12 : NodePair 3 := ⟨(1, 2), by decide⟩

private theorem nodePair3_cases (q : NodePair 3) :
    q = p01 ∨ q = p02 ∨ q = p12 := by
  obtain ⟨⟨i, j⟩, h⟩ := q
  fin_cases i <;> fin_cases j <;> simp [p01, p02, p12] at h ⊢

private def Tmem : Finset (NodePair 3) → ℝ := fun s => if p01 ∈ s then 1 else 0

private theorem rankW3t_p01 : pairRank 3 W3t p01 = 1 := by
  unfold pairRank
  have hA : Finset.univ.filter
      (fun q : NodePair 3 => pairWeight 3 W3t p01 < pairWeight 3 W3t q) = ∅ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    obtain ⟨⟨i, j⟩, h⟩ := q
    fin_cases i <;> fin_cases j <;> simp [p01, pairWeight, W3t] at h ⊢
  have hB : Finset.univ.filter (fun q : NodePair 3 =>
      pairWeight 3 W3t q = pairWeight 3 W3t p01 ∧
      pairCode 3 q ≤ pairCode 3 p01) = {p01} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    obtain ⟨⟨i, j⟩, h⟩ := q
    fin_cases i <;> fin_cases j <;> simp [p01, pairWeight, pairCode, W3t] at h ⊢
  rw [hA, hB, Finset.card_empty, Finset.card_singleton]

private theorem rankW3t_p02 : pairRank 3 W3t p02 = 2 := by
  unfold pairRank
  have hA : Finset.univ.filter
      (fun q : NodePair 3 => pairWeight 3 W3t p02 < pairWeight 3 W3t q) = ∅ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    obtain ⟨⟨i, j⟩, h⟩ := q
    fin_cases i <;> fin_cases j <;> simp [p02, pairWeight, W3t] at h ⊢
  have hB : Finset.univ.filter (fun q : NodePair 3 =>
      pairWeight 3 W3t q = pairWeight 3 W3t p02 ∧
      pairCode 3 q ≤ pairCode 3 p02) = {p01, p02} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    obtain ⟨⟨i, j⟩, h⟩ := q
    fin_cases i <;> fin_cases j <;> simp [p01, p02, pairWeight, pairCode, W3t] at h ⊢
  rw [hA, hB, Finset.card_empty]
  decide

private theorem rankW3t_p12 : pairRank 3 W3t p12 = 3 := by
  unfold pairRank
  have hA : Finset.univ.filter
      (fun q : NodePair 3 => pairWeight 3 W3t p12 < pairWeight 3 W3t q)
      = {p01, p02} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    obtain ⟨⟨i, j⟩, h⟩ := q
    fin_cases i <;> fin_cases j <;> simp [p01, p02, p12, pairWeight, W3t] at h ⊢
  have hB : Finset.univ.filter (fun q : NodePair 3 =>
      pairWeight 3 W3t q = pairWeight 3 W3t p12 ∧
      pairCode 3 q ≤ pairCode 3 p12) = {p12} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    obtain ⟨⟨i, j⟩, h⟩ := q
    fin_cases i <;> fin_cases j <;> simp [p12, pairWeight, pairCode, W3t] at h ⊢
  rw [hA, hB, Finset.card_singleton]
  decide

private theorem edges_low_tied : thresholdEdges 3 W3t 1 = {p01} := by
  unfold thresholdEdges
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases nodePair3_cases q with rfl | rfl | rfl
  · rw [rankW3t_p01]
    simp [p01]
  · rw [rankW3t_p02]
    simp [p01, p02]
  · rw [rankW3t_p12]
    simp [p01, p12]

private theorem hMono_affine : StrictMono (fun x : ℝ => 2 * x + 1) := by
  intro a b hab
  dsimp only
  linarith

private noncomputable def pMid : PMF (Fin (numPairs 3)) := PMF.pure ⟨1, by decide⟩

private noncomputable def pLow : PMF (Fin (numPairs 3)) := PMF.pure ⟨0, by decide⟩

private noncomputable def pTop : PMF (Fin (numPairs 3)) := PMF.pure ⟨2, by decide⟩

private theorem invariant_distinct_low :
    costIntegrated 3 Tmem (reweight 3 (fun x => 2 * x + 1) W3) pLow =
    costIntegrated 3 Tmem W3 pLow :=
  costIntegrated_reweight_invariant 3 (by norm_num) W3 hSymm3 hDiag3 _
    hMono_affine Tmem pLow

private theorem invariant_distinct_mid :
    costIntegrated 3 Tmem (reweight 3 (fun x => 2 * x + 1) W3) pMid =
    costIntegrated 3 Tmem W3 pMid :=
  costIntegrated_reweight_invariant 3 (by norm_num) W3 hSymm3 hDiag3 _
    hMono_affine Tmem pMid

private theorem invariant_distinct_top :
    costIntegrated 3 Tmem (reweight 3 (fun x => 2 * x + 1) W3) pTop =
    costIntegrated 3 Tmem W3 pTop :=
  costIntegrated_reweight_invariant 3 (by norm_num) W3 hSymm3 hDiag3 _
    hMono_affine Tmem pTop

private theorem invariant_tied_low :
    costIntegrated 3 Tmem (reweight 3 (fun x => 2 * x + 1) W3t) pLow =
    costIntegrated 3 Tmem W3t pLow :=
  costIntegrated_reweight_invariant 3 (by norm_num) W3t hSymm3t hDiag3t _
    hMono_affine Tmem pLow

private theorem invariant_tied_mid :
    costIntegrated 3 Tmem (reweight 3 (fun x => 2 * x + 1) W3t) pMid =
    costIntegrated 3 Tmem W3t pMid :=
  costIntegrated_reweight_invariant 3 (by norm_num) W3t hSymm3t hDiag3t _
    hMono_affine Tmem pMid

private theorem invariant_tied_top :
    costIntegrated 3 Tmem (reweight 3 (fun x => 2 * x + 1) W3t) pTop =
    costIntegrated 3 Tmem W3t pTop :=
  costIntegrated_reweight_invariant 3 (by norm_num) W3t hSymm3t hDiag3t _
    hMono_affine Tmem pTop

private theorem invariant_proportional (c : ℝ) (hc : 0 < c) :
    costIntegrated 3 Tmem (fun i j => c * W3 i j) pMid =
    costIntegrated 3 Tmem W3 pMid := by
  have hW : (fun i j : Fin 3 => c * W3 i j)
      = reweight 3 (fun x => c * x) W3 := by
    ext i j
    unfold reweight
    by_cases hij : i = j
    · subst hij
      simp [hDiag3]
    · simp [hij]
  rw [hW]
  exact costIntegrated_reweight_invariant 3 (by norm_num) W3 hSymm3 hDiag3 _
    (fun a b hab => mul_lt_mul_of_pos_left hab hc) Tmem pMid

private theorem rankWneg_p01 :
    pairRank 3 (reweight 3 (fun x => -x) W3t) p01 = 2 := by
  unfold pairRank
  have hA : Finset.univ.filter (fun q : NodePair 3 =>
      pairWeight 3 (reweight 3 (fun x => -x) W3t) p01 <
      pairWeight 3 (reweight 3 (fun x => -x) W3t) q) = {p12} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    obtain ⟨⟨i, j⟩, h⟩ := q
    fin_cases i <;> fin_cases j <;> simp [p01, p12, pairWeight, reweight, W3t] at h ⊢
  have hB : Finset.univ.filter (fun q : NodePair 3 =>
      pairWeight 3 (reweight 3 (fun x => -x) W3t) q =
      pairWeight 3 (reweight 3 (fun x => -x) W3t) p01 ∧
      pairCode 3 q ≤ pairCode 3 p01) = {p01} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    obtain ⟨⟨i, j⟩, h⟩ := q
    fin_cases i <;> fin_cases j <;> simp [p01, pairWeight, pairCode, reweight, W3t] at h ⊢
  rw [hA, hB, Finset.card_singleton, Finset.card_singleton]

private theorem rankWneg_p02 :
    pairRank 3 (reweight 3 (fun x => -x) W3t) p02 = 3 := by
  unfold pairRank
  have hA : Finset.univ.filter (fun q : NodePair 3 =>
      pairWeight 3 (reweight 3 (fun x => -x) W3t) p02 <
      pairWeight 3 (reweight 3 (fun x => -x) W3t) q) = {p12} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    obtain ⟨⟨i, j⟩, h⟩ := q
    fin_cases i <;> fin_cases j <;> simp [p02, p12, pairWeight, reweight, W3t] at h ⊢
  have hB : Finset.univ.filter (fun q : NodePair 3 =>
      pairWeight 3 (reweight 3 (fun x => -x) W3t) q =
      pairWeight 3 (reweight 3 (fun x => -x) W3t) p02 ∧
      pairCode 3 q ≤ pairCode 3 p02) = {p01, p02} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    obtain ⟨⟨i, j⟩, h⟩ := q
    fin_cases i <;> fin_cases j <;> simp [p01, p02, pairWeight, pairCode, reweight, W3t] at h ⊢
  rw [hA, hB, Finset.card_singleton]
  decide

private theorem rankWneg_p12 :
    pairRank 3 (reweight 3 (fun x => -x) W3t) p12 = 1 := by
  unfold pairRank
  have hA : Finset.univ.filter (fun q : NodePair 3 =>
      pairWeight 3 (reweight 3 (fun x => -x) W3t) p12 <
      pairWeight 3 (reweight 3 (fun x => -x) W3t) q) = ∅ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    obtain ⟨⟨i, j⟩, h⟩ := q
    fin_cases i <;> fin_cases j <;> simp [p12, pairWeight, reweight, W3t] at h ⊢
  have hB : Finset.univ.filter (fun q : NodePair 3 =>
      pairWeight 3 (reweight 3 (fun x => -x) W3t) q =
      pairWeight 3 (reweight 3 (fun x => -x) W3t) p12 ∧
      pairCode 3 q ≤ pairCode 3 p12) = {p12} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    obtain ⟨⟨i, j⟩, h⟩ := q
    fin_cases i <;> fin_cases j <;> simp [p12, pairWeight, pairCode, reweight, W3t] at h ⊢
  rw [hA, hB, Finset.card_empty, Finset.card_singleton]

private theorem edges_low_neg :
    thresholdEdges 3 (reweight 3 (fun x => -x) W3t) 1 = {p12} := by
  unfold thresholdEdges
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases nodePair3_cases q with rfl | rfl | rfl
  · rw [rankWneg_p01]
    simp [p01, p12]
  · rw [rankWneg_p02]
    simp [p02, p12]
  · rw [rankWneg_p12]
    simp [p12]

private theorem tmem_low_tied : Tmem (thresholdEdges 3 W3t 1) = 1 := by
  simp [edges_low_tied, Tmem]

private theorem tmem_low_neg :
    Tmem (thresholdEdges 3 (reweight 3 (fun x => -x) W3t) 1) = 0 := by
  simp [edges_low_neg, Tmem, p01, p12]

end DomainsTest.Biology.CostIntegrationInvariance
