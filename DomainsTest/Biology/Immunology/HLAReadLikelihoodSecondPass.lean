/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Immunology.HLAReadLikelihoodSecondPass

/-! # Tests for the Q93 fallback and likelihood-share second pass

On `Bool` candidates with one unaligned and one aligned read pair, a positive prior and an
insert-supported run, both alleles of `readLikelihood_fallback_and_share_second_pass` exist
with likelihood-share weights in `[0, 1]`, and the fallback is least for ends of lengths two
and one. The aligned pair takes the both-aligned weight branch, with a share strictly between
`0` and `1` and below `1 / 2`, and the matching candidate maximizes the first-pass posterior.
-/

@[expose] public section

namespace DomainsTest.Biology.Immunology.HLAReadLikelihoodSecondPass

open scoped NNReal
open Domains.Biology.Immunology.HLAReadLikelihood
open Domains.Biology.StatisticalGenetics.ReadMixtureContamination
open WantedExt.Biology.HLAReadLikelihoodWanted

def testEnd : ReadEnd := ⟨2, fun _ => 0, fun _ => 10⟩

def unalignedRead : ReadPair Bool :=
  { left := testEnd, right := testEnd, insertSize := 5, alignment := fun _ => none }

def alignedRead : ReadPair Bool :=
  { left := testEnd, right := testEnd, insertSize := 5,
    alignment := fun
      | true => some (fun _ => (0 : Fin 4), fun _ => (0 : Fin 4))
      | false => some (fun _ => (1 : Fin 4), fun _ => (1 : Fin 4)) }

def singleAlignedRead : ReadPair Bool :=
  { left := testEnd, right := testEnd, insertSize := 5,
    alignment := fun
      | true => some (fun _ => (0 : Fin 4), fun _ => (0 : Fin 4))
      | false => none }

theorem pairLikelihood_unalignedRead_pos (run : List ℕ) (a : Bool) :
    0 < pairLikelihood run unalignedRead a := by
  have h : unalignedRead.alignment a = none := rfl
  unfold pairLikelihood
  rw [h]
  exact pow_pos (div_pos (phredErrorProb_mem_Ioc 93).1 (by norm_num)) _

theorem pairLikelihood_alignedRead_pos (a : Bool) :
    0 < pairLikelihood [5] alignedRead a := by
  have hfreq : insertFrequency [5] 5 = 1 := by
    have hl : [5].length = 1 := rfl
    simp [insertFrequency, hl]
  have hlik : ∀ x : Fin testEnd.length → Fin 4, 0 < testEnd.likelihood x := by
    intro x
    unfold ReadEnd.likelihood
    apply Finset.prod_pos
    intro i _
    apply emission_pos
    change (0 : ℝ≥0) < 10
    norm_num
  have hins : alignedRead.insertSize = 5 := rfl
  cases a with
  | true =>
    have h : alignedRead.alignment true =
        some (fun _ => (0 : Fin 4), fun _ => (0 : Fin 4)) := rfl
    unfold pairLikelihood
    rw [h, hins, hfreq]
    exact mul_pos (mul_pos (hlik _) (hlik _)) zero_lt_one
  | false =>
    have h : alignedRead.alignment false =
        some (fun _ => (1 : Fin 4), fun _ => (1 : Fin 4)) := rfl
    unfold pairLikelihood
    rw [h, hins, hfreq]
    exact mul_pos (mul_pos (hlik _) (hlik _)) zero_lt_one

theorem shareWeight_singleAligned_eq_one :
    likelihoodShareWeight [5] singleAlignedRead false true = 1 := by
  rfl

theorem insertFrequency_run5 : insertFrequency [5] 5 = 1 := by
  have hl : [5].length = 1 := rfl
  simp [insertFrequency, hl]

theorem phredErrorProb_ten : phredErrorProb 10 = 1 / 10 := by
  norm_num [phredErrorProb]

theorem testEnd_likelihood_match :
    testEnd.likelihood (fun _ => (0 : Fin 4)) = (9 / 10) ^ 2 := by
  have hem : emission (10 : ℝ≥0) 0 0 = 9 / 10 := by
    rw [emission_eq, ite_eq_left rfl, phredErrorProb_ten]
    norm_num
  change (∏ _i : Fin 2, emission (10 : ℝ≥0) 0 0) = (9 / 10) ^ 2
  simp only [Fin.prod_univ_two, hem]
  norm_num

theorem testEnd_likelihood_mismatch :
    testEnd.likelihood (fun _ => (1 : Fin 4)) = (1 / 30) ^ 2 := by
  have hne : (0 : Fin 4) ≠ 1 := by decide
  have hem : emission (10 : ℝ≥0) 1 0 = 1 / 30 := by
    simp only [emission_eq, hne, phredErrorProb_ten]
    norm_num
  change (∏ _i : Fin 2, emission (10 : ℝ≥0) 1 0) = (1 / 30) ^ 2
  simp only [Fin.prod_univ_two, hem]
  norm_num

theorem pairLikelihood_alignedRead_true :
    pairLikelihood [5] alignedRead true = (9 / 10) ^ 2 * (9 / 10) ^ 2 * 1 := by
  have h : alignedRead.alignment true =
      some (fun _ => (0 : Fin 4), fun _ => (0 : Fin 4)) := rfl
  have hins : alignedRead.insertSize = 5 := rfl
  unfold pairLikelihood
  rw [h, hins, insertFrequency_run5]
  change testEnd.likelihood (fun _ => (0 : Fin 4)) *
    testEnd.likelihood (fun _ => (0 : Fin 4)) * 1 = (9 / 10) ^ 2 * (9 / 10) ^ 2 * 1
  rw [testEnd_likelihood_match]

theorem pairLikelihood_alignedRead_false :
    pairLikelihood [5] alignedRead false = (1 / 30) ^ 2 * (1 / 30) ^ 2 * 1 := by
  have h : alignedRead.alignment false =
      some (fun _ => (1 : Fin 4), fun _ => (1 : Fin 4)) := rfl
  have hins : alignedRead.insertSize = 5 := rfl
  unfold pairLikelihood
  rw [h, hins, insertFrequency_run5]
  change testEnd.likelihood (fun _ => (1 : Fin 4)) *
    testEnd.likelihood (fun _ => (1 : Fin 4)) * 1 = (1 / 30) ^ 2 * (1 / 30) ^ 2 * 1
  rw [testEnd_likelihood_mismatch]

theorem pairLikelihood_alignedRead_lt :
    pairLikelihood [5] alignedRead false < pairLikelihood [5] alignedRead true := by
  rw [pairLikelihood_alignedRead_false, pairLikelihood_alignedRead_true]
  norm_num

theorem shareWeight_bothAligned_eq_share :
    likelihoodShareWeight [5] alignedRead true false =
      pairLikelihood [5] alignedRead false /
        (pairLikelihood [5] alignedRead false + pairLikelihood [5] alignedRead true) := by
  rfl

theorem shareWeight_bothAligned_mem_Ioo :
    likelihoodShareWeight [5] alignedRead true false ∈ Set.Ioo 0 1 := by
  rw [shareWeight_bothAligned_eq_share]
  have hla := pairLikelihood_alignedRead_pos false
  have hlw := pairLikelihood_alignedRead_pos true
  exact ⟨div_pos hla (add_pos hla hlw), (div_lt_one (add_pos hla hlw)).mpr (by linarith)⟩

theorem shareWeight_bothAligned_lt_half :
    likelihoodShareWeight [5] alignedRead true false < 1 / 2 := by
  rw [shareWeight_bothAligned_eq_share]
  have hla := pairLikelihood_alignedRead_pos false
  have hlw := pairLikelihood_alignedRead_pos true
  have hlt := pairLikelihood_alignedRead_lt
  rw [div_lt_iff₀ (add_pos hla hlw)]
  linarith

theorem test_first_pass_maximizer_true :
    IsMaxOn (posterior (fun _ => 1) [5] [unalignedRead, alignedRead]) Set.univ true := by
  have hpos : ∀ a : Bool, 0 < (fun _ => (1 : ℝ)) a *
      readsLikelihood [5] [unalignedRead, alignedRead] a := by
    intro a
    have hr1 := pairLikelihood_unalignedRead_pos [5] a
    have hr2 := pairLikelihood_alignedRead_pos a
    rw [readsLikelihood_eq_prod]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact mul_pos zero_lt_one (mul_pos hr1 hr2)
  have he : 0 < MathlibExt.Probability.Statistics.Bayesian.finiteEvidence
      (fun _ => (1 : ℝ)) (readsLikelihood [5] [unalignedRead, alignedRead]) := by
    unfold MathlibExt.Probability.Statistics.Bayesian.finiteEvidence
    exact Finset.sum_pos (fun a _ => hpos a) Finset.univ_nonempty
  rw [isMaxOn_posterior_iff _ _ _ he, isMaxOn_iff]
  intro a _
  cases a with
  | true => exact le_rfl
  | false =>
    change (fun _ => (1 : ℝ)) false *
        readsLikelihood [5] [unalignedRead, alignedRead] false ≤
      (fun _ => (1 : ℝ)) true * readsLikelihood [5] [unalignedRead, alignedRead] true
    rw [readsLikelihood_eq_prod, readsLikelihood_eq_prod]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul]
    have hun : ∀ a : Bool, pairLikelihood [5] unalignedRead a =
        unalignedPenalty testEnd.length testEnd.length := by
      intro a
      have h : unalignedRead.alignment a = none := rfl
      unfold pairLikelihood
      rw [h]
      rfl
    rw [hun false, hun true]
    exact mul_le_mul_of_nonneg_left pairLikelihood_alignedRead_lt.le
      (pow_pos (div_pos (phredErrorProb_mem_Ioc 93).1 (by norm_num)) _).le

theorem test_two_pass_call :
    ∃ w : Bool, IsMaxOn (posterior (fun _ => 1) [5] [unalignedRead, alignedRead]) Set.univ w ∧
      (∀ a : Bool, ∀ r ∈ [unalignedRead, alignedRead],
        likelihoodShareWeight [5] r w a ∈ Set.Icc 0 1) ∧
      ∃ v : Bool, IsMaxOn (shareLogScore (fun _ => 1) [5] [unalignedRead, alignedRead] w)
        Set.univ v := by
  have hr : ∀ a : Bool, ∀ r ∈ [unalignedRead, alignedRead],
      0 < pairLikelihood [5] r a := by
    intro a r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact pairLikelihood_unalignedRead_pos [5] a
    · exact pairLikelihood_alignedRead_pos a
  exact readLikelihood_fallback_and_share_second_pass.2 (fun _ => 1) [5]
    [unalignedRead, alignedRead] (fun _ => zero_lt_one) hr

theorem test_fallback_two_one :
    IsLeast (Set.range fun b : (Fin 2 → Fin 4) × (Fin 1 → Fin 4) =>
      (∏ i, emission 93 ((fun _ => (0 : Fin 4)) i) (b.1 i)) *
        ∏ j, emission 93 ((fun _ => (0 : Fin 4)) j) (b.2 j))
      (unalignedPenalty 2 1) :=
  (readLikelihood_fallback_and_share_second_pass (A := Bool)).1 2 1 (fun _ => 0) (fun _ => 0)

end DomainsTest.Biology.Immunology.HLAReadLikelihoodSecondPass
