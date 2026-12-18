/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.BarcodeCorrection
import Domains.Biology.Immunology.HLAReadLikelihood
import Mathlib.Tactic.NormNum

open Finset
open scoped NNReal
open Domains.Biology.StatisticalGenetics.ReadMixtureContamination
open Domains.Biology.Omics.BarcodeCorrection

/-! Words over the DNA letters `Fin 4`, read as `A, C, G, T` in this order. -/

/-! ### The error model -/

-- Reading `AG` when the true barcode is `AC`, with error probabilities `1/10` and `1/100`: the
-- first base is read correctly (`9/10`) and the second is read as one given other letter
-- (`(1/100) / 3`), so `P(AG | AC) = 3/1000`.
example : substitutionLikelihood (α := Fin 4) ![1 / 10, 1 / 100] ![0, 1] ![0, 2] = 3 / 1000 := by
  norm_num [substitutionLikelihood, Fin.prod_univ_two]

-- With a single letter there is no other letter to read, and the likelihood of the true word
-- summed over all words need not be `1`: the hypothesis `|α| ≥ 2` of the normalization is needed.
example : ∑ b, substitutionLikelihood (α := Fin 1) ![1 / 2] ![0] b = 1 / 2 := by
  norm_num [substitutionLikelihood]

-- For the DNA letters and Phred qualities, the likelihood is the read-end likelihood used for HLA
-- allele typing: the product over positions of the single-base emission probabilities.
example {L : ℕ} (Q : Fin L → ℝ≥0) (c b : Fin L → Fin 4) :
    substitutionLikelihood (fun i => phredErrorProb (Q i)) c b =
      Domains.Biology.Immunology.HLAReadLikelihood.ReadEnd.likelihood ⟨L, b, Q⟩ c :=
  substitutionLikelihood_eq_prod_alleleCallProb Q c b

/-! ### Candidates -/

-- The observed barcode `ACA` has the candidates `ACG` and `ACT` in the whitelist
-- `{ACG, ACT, TTT}`; `TTT` differs from it at all three positions.
example : barcodeCandidates ({![0, 1, 2], ![0, 1, 3], ![3, 3, 3]} : Finset (Fin 3 → Fin 4))
    ![0, 1, 0] = {![0, 1, 2], ![0, 1, 3]} := by
  decide

/-! ### The correction rule -/

private lemma barcodeTest_phredErrorProb_mem (Q : ℝ≥0) (hQ : 0 < Q) :
    0 < phredErrorProb Q ∧ phredErrorProb Q < 1 := by
  refine ⟨(phredErrorProb_mem_Ioc Q).1, ?_⟩
  have h0 : phredErrorProb 0 = 1 := by simp [phredErrorProb]
  exact h0 ▸ strictAnti_phredErrorProb hQ

-- A barcode with a single candidate of positive prior has posterior `1` there, and is corrected.
example : correctBarcode ({![0, 1, 2], ![3, 3, 3]} : Finset (Fin 3 → Fin 4)) (fun _ => 5)
    (fun _ => 20) ![0, 1, 0] = some ![0, 1, 2] := by
  have hC : barcodeCandidates ({![0, 1, 2], ![3, 3, 3]} : Finset (Fin 3 → Fin 4)) ![0, 1, 0] =
      {![0, 1, 2]} := by
    decide
  have he : ∀ j : Fin 3, 0 < phredErrorProb ((fun _ => (20 : ℝ≥0)) j) ∧
      phredErrorProb ((fun _ => (20 : ℝ≥0)) j) < 1 := fun _ =>
    barcodeTest_phredErrorProb_mem 20 (by norm_num)
  have hspec := barcodePosterior_spec ({![0, 1, 2], ![3, 3, 3]} : Finset (Fin 3 → Fin 4))
    (fun _ => 5) (fun i => phredErrorProb ((fun _ => (20 : ℝ≥0)) i)) ![0, 1, 0] (fun _ => 2)
    (by rw [hC]; decide)
  have hsum := ((hspec.2.1 (fun _ _ => by norm_num) he
    ⟨![0, 1, 2], by rw [hC]; exact mem_singleton_self _, by norm_num⟩).2.2)
  rw [hC, sum_singleton] at hsum
  refine ((correctBarcode_spec _ (fun _ _ => by norm_num) _ _).1 _).2 ⟨?_, ?_⟩
  · rw [hC]
    exact mem_singleton_self _
  · rw [hsum]
    norm_num

-- Two candidates that differ from the observed barcode at the same position and have the same
-- prior split the posterior equally, `1/2` each, which is below `0.975`: no correction.
example : correctBarcode ({![0, 1, 2], ![0, 1, 3]} : Finset (Fin 3 → Fin 4)) (fun _ => 1)
    (fun _ => 30) ![0, 1, 0] = none := by
  have hC : barcodeCandidates ({![0, 1, 2], ![0, 1, 3]} : Finset (Fin 3 → Fin 4)) ![0, 1, 0] =
      {![0, 1, 2], ![0, 1, 3]} := by
    decide
  have he : ∀ j : Fin 3, 0 < phredErrorProb ((fun _ => (30 : ℝ≥0)) j) ∧
      phredErrorProb ((fun _ => (30 : ℝ≥0)) j) < 1 := fun _ =>
    barcodeTest_phredErrorProb_mem 30 (by norm_num)
  have hspec := barcodePosterior_spec ({![0, 1, 2], ![0, 1, 3]} : Finset (Fin 3 → Fin 4))
    (fun _ => 1) (fun i => phredErrorProb ((fun _ => (30 : ℝ≥0)) i)) ![0, 1, 0] (fun _ => 2)
    (by rw [hC]; decide)
  have hmem₁ : (![0, 1, 2] : Fin 3 → Fin 4) ∈
      barcodeCandidates ({![0, 1, 2], ![0, 1, 3]} : Finset (Fin 3 → Fin 4)) ![0, 1, 0] := by
    rw [hC]; decide
  have hmem₂ : (![0, 1, 3] : Fin 3 → Fin 4) ∈
      barcodeCandidates ({![0, 1, 2], ![0, 1, 3]} : Finset (Fin 3 → Fin 4)) ![0, 1, 0] := by
    rw [hC]; decide
  have hsum := ((hspec.2.1 (fun _ _ => by norm_num) he ⟨_, hmem₁, by norm_num⟩).2.2)
  have hratio := hspec.2.2.1 _ hmem₁ _ hmem₂ rfl
  rw [hC, sum_pair (by decide)] at hsum
  simp only [mul_one] at hratio
  refine (correctBarcode_spec _ (fun _ _ => by norm_num) _ _).2.1.2 fun c hc => ?_
  rw [hC, mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl <;> linarith

-- A lower-quality base attracts the correction: with equal priors, the candidate that differs from
-- `ACA` at the first base, of quality `10`, has a larger posterior than the one that differs at
-- the third base, of quality `30`.
example : barcodePosterior ({![1, 1, 0], ![0, 1, 2]} : Finset (Fin 3 → Fin 4)) (fun _ => 1)
      (fun i => phredErrorProb (![10, 30, 30] i)) ![0, 1, 0] ![0, 1, 2] <
    barcodePosterior ({![1, 1, 0], ![0, 1, 2]} : Finset (Fin 3 → Fin 4)) (fun _ => 1)
      (fun i => phredErrorProb (![10, 30, 30] i)) ![0, 1, 0] ![1, 1, 0] := by
  have hC : barcodeCandidates ({![1, 1, 0], ![0, 1, 2]} : Finset (Fin 3 → Fin 4)) ![0, 1, 0] =
      {![1, 1, 0], ![0, 1, 2]} := by
    decide
  -- The candidate `CCA` differs at position `0`, the candidate `ACG` at position `2`.
  let i : (Fin 3 → Fin 4) → Fin 3 := fun c => if c = ![1, 1, 0] then 0 else 2
  have hi : ∀ c ∈ barcodeCandidates ({![1, 1, 0], ![0, 1, 2]} : Finset (Fin 3 → Fin 4))
      ![0, 1, 0], (![0, 1, 0] : Fin 3 → Fin 4) (i c) ≠ c (i c) := by
    rw [hC]; decide
  have he : ∀ j : Fin 3, 0 < phredErrorProb (![10, 30, 30] j) ∧
      phredErrorProb (![10, 30, 30] j) < 1 := by
    intro j
    fin_cases j <;> exact barcodeTest_phredErrorProb_mem _ (by norm_num)
  have hspec := barcodePosterior_spec ({![1, 1, 0], ![0, 1, 2]} : Finset (Fin 3 → Fin 4))
    (fun _ => 1) (fun i => phredErrorProb (![10, 30, 30] i)) ![0, 1, 0] i hi
  refine (hspec.2.2.2 (fun _ _ => by norm_num) he _ (by rw [hC]; decide) _ (by rw [hC]; decide)
    one_pos rfl).2 ?_
  exact strictAnti_phredErrorProb (show (10 : ℝ≥0) < 30 by norm_num)

-- With signed prior weights the tie-break acts. The candidates `ACC`, `ACG` and `ACT` of `ACA`
-- differ from it at the same position, so with prior weights `-1`, `1` and `1` their posteriors are
-- `-1`, `1` and `1`: two candidates reach `0.975`, and the rule picks the lexicographically first,
-- `ACG`.
example : correctBarcode ({![0, 1, 1], ![0, 1, 2], ![0, 1, 3]} : Finset (Fin 3 → Fin 4))
    (fun c => if c = ![0, 1, 1] then -1 else 1) (fun _ => 20) ![0, 1, 0] = some ![0, 1, 2] := by
  have hC : barcodeCandidates ({![0, 1, 1], ![0, 1, 2], ![0, 1, 3]} : Finset (Fin 3 → Fin 4))
      ![0, 1, 0] = {![0, 1, 1], ![0, 1, 2], ![0, 1, 3]} := by
    decide
  have he := barcodeTest_phredErrorProb_mem 20 (by norm_num)
  have ho : 0 < phredErrorProb 20 / (1 - phredErrorProb 20) := div_pos he.1 (sub_pos.2 he.2)
  have h₂ : (![0, 1, 2] : Fin 3 → Fin 4) ≠ ![0, 1, 1] := by decide
  have h₃ : (![0, 1, 3] : Fin 3 → Fin 4) ≠ ![0, 1, 1] := by decide
  have hspec := (barcodePosterior_spec ({![0, 1, 1], ![0, 1, 2], ![0, 1, 3]} :
    Finset (Fin 3 → Fin 4)) (fun c => if c = ![0, 1, 1] then -1 else 1)
    (fun _ => phredErrorProb 20) ![0, 1, 0] (fun _ => 2) (by rw [hC]; decide)).1 (fun _ => he.2)
  rw [hC] at hspec
  -- Each posterior is the prior weight: the odds are equal and the weights sum to `1`.
  have hp : ∀ c ∈ ({![0, 1, 1], ![0, 1, 2], ![0, 1, 3]} : Finset (Fin 3 → Fin 4)),
      barcodePosterior ({![0, 1, 1], ![0, 1, 2], ![0, 1, 3]} : Finset (Fin 3 → Fin 4))
        (fun c => if c = ![0, 1, 1] then -1 else 1) (fun _ => phredErrorProb 20) ![0, 1, 0] c =
      if c = ![0, 1, 1] then -1 else 1 := by
    intro c hc
    rw [hspec c hc, sum_insert (by decide), sum_insert (by decide), sum_singleton,
      ite_eq_left rfl, ite_eq_right h₂, ite_eq_right h₃,
      show ∀ o : ℝ, -1 * o + (1 * o + 1 * o) = o from fun o => by ring, mul_div_assoc,
      div_self ho.ne', mul_one]
  have hmem : (![0, 1, 2] : Fin 3 → Fin 4) ∈
      barcodeCandidates ({![0, 1, 1], ![0, 1, 2], ![0, 1, 3]} : Finset (Fin 3 → Fin 4))
        ![0, 1, 0] := by
    rw [hC]; decide
  have hp₁ := hp ![0, 1, 1] (by decide)
  have hp₂ := hp ![0, 1, 2] (by decide)
  have hp₃ := hp ![0, 1, 3] (by decide)
  rw [ite_eq_left rfl] at hp₁
  rw [ite_eq_right h₂] at hp₂
  rw [ite_eq_right h₃] at hp₃
  unfold correctBarcode
  dsimp only
  split
  · rename_i h
    rw [Option.some_inj]
    apply toLex.injective
    rw [toLex_ofLex]
    refine le_antisymm (min'_le _ _ (mem_map_of_mem _ (mem_filter.2 ⟨hmem, fun c' hc' => ?_⟩)))
      (le_min' _ _ _ fun y hy => ?_)
    · rw [hC, mem_insert, mem_insert, mem_singleton] at hc'
      rcases hc' with rfl | rfl | rfl
      · rw [hp₁, hp₂]; norm_num
      · exact le_rfl
      · rw [hp₃, hp₂]
    · obtain ⟨z, hz, rfl⟩ := mem_map.1 hy
      obtain ⟨hzC, hzmax⟩ := mem_filter.1 hz
      rw [hC, mem_insert, mem_insert, mem_singleton] at hzC
      rcases hzC with rfl | rfl | rfl
      · have := hzmax _ hmem
        rw [hp₁, hp₂] at this
        norm_num at this
      · exact le_rfl
      · exact (Pi.toLex_strictMono (Pi.lt_def.2 ⟨fun i => by fin_cases i <;> decide, 2,
          by decide⟩ : (![0, 1, 2] : Fin 3 → Fin 4) < ![0, 1, 3])).le
  · rename_i h
    exact absurd ⟨⟨_, hmem, by rw [ite_eq_right h₂]; norm_num⟩, _, hmem, by rw [hp₂]; norm_num⟩ h

/-! ### UMI counts -/

-- Within one cell barcode and gene: `AA` has 10 reads, `AC` has 2 and is merged into `AA`, `GT` has
-- 3 and differs from both at two positions. Two molecules remain.
private def barcodeTestUmiReads (u : Fin 2 → Fin 4) : ℕ :=
  if u = ![0, 0] then 10 else if u = ![0, 1] then 2 else if u = ![2, 3] then 3 else 0

example : umiCount barcodeTestUmiReads = 2 := by
  decide

-- Merges compose: `AA`, `AC` and `CC` have `10`, `5` and `2` reads; `AC` is merged into `AA` and
-- `CC` into `AC`, so one molecule remains.
private def barcodeTestUmiChain (u : Fin 2 → Fin 4) : ℕ :=
  if u = ![0, 0] then 10 else if u = ![0, 1] then 5 else if u = ![1, 1] then 2 else 0

example : umiCount barcodeTestUmiChain = 1 := by
  decide
