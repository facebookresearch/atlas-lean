/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Immunology.HLAReadLikelihood

/-! # Exact checks for the two-pass HLA allele call

The first-pass examples use joint normalization over two alleles. The second-pass comparison
isolates the sequence log gains and the log prior, with the full log insert term on both sides.
The examples are constructed for these tests; they are not observations from the study.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344> (model tested). -/

noncomputable section

namespace DomainsTest.Biology.Immunology.HLAReadLikelihood

open Domains.Biology.Immunology.HLAReadLikelihood
open Domains.Biology.StatisticalGenetics.ReadMixtureContamination
open MathlibExt.Probability.Statistics.Bayesian
open scoped NNReal

private theorem q10 : phredErrorProb 10 = 1 / 10 := by norm_num [phredErrorProb]
private theorem q20 : phredErrorProb 20 = 1 / 100 := by norm_num [phredErrorProb]
private theorem q30 : phredErrorProb 30 = 1 / 1000 := by norm_num [phredErrorProb]

-- At Q30 the four masses for an underlying G are checked separately, not just summed.
example : emission 30 2 0 = 1 / 3000 ∧ emission 30 2 1 = 1 / 3000 ∧
    emission 30 2 2 = 999 / 1000 ∧ emission 30 2 3 = 1 / 3000 := by
  norm_num [emission_eq, q30]

example : emission 0 0 0 = 0 ∧ emission 0 0 1 = 1 / 3 := by
  norm_num [emission_eq, phredErrorProb]

private def oneBase (b : Fin 4) (q : ℝ≥0) : ReadEnd := ⟨1, fun _ => b, fun _ => q⟩

-- A paired observation (A at Q10, C at Q20). Only the first end distinguishes the alleles.
private def pair : ReadPair Bool where
  left := oneBase 0 10
  right := oneBase 1 20
  insertSize := 150
  alignment a := some (fun _ => if a then 0 else 2, fun _ => 1)

private def run : List ℕ := [150, 151, 150]

private theorem pair_eval (a : Bool) : pairLikelihood run pair a =
    emission 10 (if a then 0 else 2) 0 * emission 20 1 1 * (2 / 3) := by
  change (∏ _ : Fin 1, emission 10 (if a then 0 else 2) 0) *
    (∏ _ : Fin 1, emission 20 1 1) * insertFrequency run 150 = _
  norm_num [insertFrequency, run, List.count_cons]

private theorem pair_true : pairLikelihood run pair true = 297 / 500 := by
  norm_num [pair_eval, emission_eq, q10, q20]

private theorem pair_false : pairLikelihood run pair false = 11 / 500 := by
  norm_num [pair_eval, emission_eq, q10, q20]

-- Three matches in the insert histogram would give different answers from the two above.
example : insertFrequency run 150 = 2 / 3 ∧ insertFrequency run 149 = 0 := by
  norm_num [insertFrequency, run, List.count_cons]

private def prior (a : Bool) : ℝ := if a then 1 / 31 else 30 / 31

-- The prior flips the first winner despite the 27:1 sequence likelihood ratio.
private theorem first_probs : posterior prior run [pair] false = 10 / 19 ∧
    posterior prior run [pair] true = 9 / 19 := by
  norm_num [posterior, finitePosterior, finiteEvidence, readsLikelihood_eq_prod,
    Fintype.sum_bool, pair_false, pair_true, prior]

example : ∑ a, posterior prior run [pair] a = 1 := by
  norm_num [Fintype.sum_bool, first_probs.1, first_probs.2]

-- Repeating the observation squares the likelihood ratio; it is not deduplicated.
example : posterior prior run [pair, pair] true = 243 / 253 := by
  norm_num [posterior, finitePosterior, finiteEvidence, readsLikelihood_eq_prod,
    Fintype.sum_bool, pair_false, pair_true, prior]

private def gain₀ := Real.log (33 / 1000) - Real.log (unalignedPenalty 1 1)

private theorem gains : sequenceGain pair false = gain₀ ∧
    sequenceGain pair true = gain₀ + Real.log 27 := by
  have obs (a : Bool) : sequenceGain pair a =
      (if 0 < emission 10 (if a then 0 else 2) 0 * emission 20 1 1 then
        Real.log (emission 10 (if a then 0 else 2) 0 * emission 20 1 1) -
          Real.log (unalignedPenalty 1 1) else 0) := by
    have end₁ (b : Fin 4) (q : ℝ≥0) (x : Fin 4) :
        (oneBase b q).likelihood (fun _ => x) = emission q x b := by
      change (∏ _ : Fin 1, emission q x b) = _
      simp
    simp only [sequenceGain, pair, end₁]
    rfl
  norm_num [obs, gain₀, emission_eq, q10, q20]
  rw [show (891 / 1000 : ℝ) = 33 / 1000 * 27 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem gain₀_pos : 0 < gain₀ := by
  have h₁ : phredErrorProb 93 ≤ 1 / 10 := q10 ▸ strictAnti_phredErrorProb.antitone (by norm_num)
  have h₂ := (phredErrorProb_mem_Ioc 93).1
  apply sub_pos.mpr (Real.log_lt_log (pow_pos (div_pos h₂ (by norm_num)) _) ?_)
  change (phredErrorProb 93 / 3) ^ (1 + 1) < 33 / 1000
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 1 / 10 + phredErrorProb 93 by linarith)]

private theorem shared_weights : secondWeight pair false false = 1 / 2 ∧
    secondWeight pair false true =
      (gain₀ + Real.log 27) / (gain₀ + Real.log 27 + gain₀) := by
  have aligned (a : Bool) : (pair.alignment a).isSome = true := rfl
  simp only [secondWeight, aligned, Bool.and_self, ite_true, gains.1, gains.2]
  exact ⟨by field_simp [gain₀_pos.ne']; ring, trivial⟩

private theorem second_single (a : Bool) : secondScore prior run [pair] false a =
    ↑(Real.log (prior a) + secondWeight pair false a * sequenceGain pair a + Real.log (2 / 3)) := by
  have hp : 0 < prior a := by cases a <;> norm_num [prior]
  have hr : 0 < pairLikelihood run pair a := by cases a <;> norm_num [pair_false, pair_true]
  have hi : insertFrequency run pair.insertSize = 2 / 3 := by
    norm_num [pair, insertFrequency, run, List.count_cons]
  rw [secondScore_eq prior run [pair] false a hp (by simpa using hr)]
  have aligned : (pair.alignment a).isSome = true := rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, aligned,
    ite_true, hi]

-- The probability-scale multiplier predicted the opposite call on this same observation.
-- Writing x for the smaller sequence gain and d = log 27 for the gain gap, the second
-- pass reduces the sequence advantage to (x+d)²/(2x+d) − x/2 < d < log 30, the prior gap.
private theorem second_order : secondScore prior run [pair] false true <
    secondScore prior run [pair] false false := by
  rw [second_single, second_single, WithBot.coe_lt_coe, shared_weights.1, shared_weights.2,
    gains.1, gains.2]
  have hd : 0 < Real.log 27 := Real.log_pos (by norm_num)
  have hx := gain₀_pos
  have hden : 0 < gain₀ + Real.log 27 + gain₀ := by linarith
  have hgap : (gain₀ + Real.log 27) / (gain₀ + Real.log 27 + gain₀) * (gain₀ + Real.log 27) <
      1 / 2 * gain₀ + Real.log 27 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [mul_pos hx hd]
  have hprior := Real.log_lt_log (by norm_num : (0 : ℝ) < 27) (by norm_num : (27 : ℝ) < 30)
  norm_num [prior, Real.log_div] at *
  linarith

example : IsAlleleCall prior run [pair] false false ∧
    ¬ IsAlleleCall prior run [pair] false true := by
  have he : 0 < finiteEvidence prior (readsLikelihood run [pair]) := by
    norm_num [finiteEvidence, Fintype.sum_bool, prior, readsLikelihood_eq_prod, pair_false, pair_true]
  norm_num [IsAlleleCall, he, isMaxOn_iff, Bool.forall_bool, first_probs.1, first_probs.2,
    second_order.le, not_le_of_gt second_order]

private def partialPair : ReadPair Bool where
  left := oneBase 0 10
  right := ⟨2, fun _ => 3, fun _ => 30⟩
  insertSize := 150
  alignment a := if a then some (fun _ => 0, fun _ => 3) else none

-- Unequal end lengths: a missed alignment pays for all three bases, even if the insert
-- was never seen. A candidate-only alignment is not discounted against that missed alignment.
example : pairLikelihood [] partialPair false = ((10 : ℝ) ^ (-9.3 : ℝ) / 3) ^ 3 := by
  change unalignedPenalty 1 2 = _
  norm_num [unalignedPenalty, phredErrorProb]

example : secondWeight partialPair false true = 1 := by
  simp [secondWeight, partialPair]

-- The insert term is kept for a candidate-only alignment too. No-alignment baselines cancel.
example : secondScore (fun _ => 1) run [partialPair] false true =
    ↑(sequenceGain partialPair true + Real.log (2 / 3)) := by
  have he : 0 < pairLikelihood run partialPair true := by
    change 0 < (∏ _ : Fin 1, emission 10 0 0) * (∏ _ : Fin 2, emission 30 3 3) *
      insertFrequency run 150
    norm_num [emission_eq, q10, q30, run, insertFrequency, List.count_cons]
  rw [secondScore_eq _ _ _ _ _ (by norm_num) (by simpa using he)]
  have ha : (partialPair.alignment true).isSome = true := rfl
  have hw : secondWeight partialPair false true = 1 := by simp [secondWeight, partialPair]
  have hi : insertFrequency run partialPair.insertSize = 2 / 3 := by
    norm_num [partialPair, insertFrequency, run, List.count_cons]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ha, ite_true, hi,
    hw, one_mul, Real.log_one, zero_add]

example : secondScore (fun _ => 1) [] [partialPair] true false = ↑(0 : ℝ) ∧
    secondScore (fun _ => 1) [] [partialPair] true true = ⊥ := by
  have h₁ : 0 < pairLikelihood [] partialPair false :=
    pow_pos (div_pos (phredErrorProb_mem_Ioc 93).1 (by norm_num)) _
  have h₂ : pairLikelihood [] partialPair true = 0 := by
    simp [pairLikelihood, partialPair, insertFrequency]
  constructor
  · rw [secondScore_eq _ _ _ _ _ (by norm_num) (by simpa using h₁)]
    simp [sequenceGain, partialPair]
  · simp [secondScore, h₂]

-- Give each candidate one exclusive copy of the same observation. The raw posteriors tie.
-- Taking true first halves only its own sequence gain, making false the strict second winner.
private def mirroredPair : ReadPair Bool :=
  { partialPair with alignment := fun a => partialPair.alignment a.not }

example : IsAlleleCall (fun _ => 1) run [partialPair, mirroredPair] true false ∧
    ¬ IsAlleleCall (fun _ => 1) run [partialPair, mirroredPair] true true := by
  let x := sequenceGain partialPair true
  let t := pairLikelihood run partialPair true
  let u := unalignedPenalty 1 2
  have ht : 0 < t := by
    change 0 < (∏ _ : Fin 1, emission 10 0 0) * (∏ _ : Fin 2, emission 30 3 3) *
      insertFrequency run 150
    norm_num [emission_eq, q10, q30, insertFrequency, run, List.count_cons]
  have hu : 0 < u := pow_pos (div_pos (phredErrorProb_mem_Ioc 93).1 (by norm_num)) _
  have hx : 0 < x := by
    let p : ℝ := (∏ _ : Fin 1, emission 10 0 0) * ∏ _ : Fin 2, emission 30 3 3
    have hp : 1 / 2 < p := by norm_num [p, emission_eq, q10, q30]
    have hq : phredErrorProb 93 ≤ 1 := phredErrorProb_le_one _
    have hsmall : u < 1 / 2 := by
      have h := pow_le_pow_left₀ (div_nonneg (phredErrorProb_nonneg 93) (by norm_num))
        (div_le_div_of_nonneg_right hq (by norm_num : (0 : ℝ) ≤ 3)) 3
      norm_num at h
      change (phredErrorProb 93 / 3) ^ 3 < 1 / 2
      linarith
    change 0 < (if 0 < p then Real.log p - Real.log u else 0)
    rw [ite_eq_left (show 0 < p by linarith)]
    exact sub_pos.mpr (Real.log_lt_log hu (hsmall.trans hp))
  have L (a : Bool) : readsLikelihood run [partialPair, mirroredPair] a = t * u := by
    rw [readsLikelihood_eq_prod]
    cases a <;> change _ * (_ * 1) = t * u
    · change u * (t * 1) = t * u
      ring
    · change t * (u * 1) = t * u
      ring
  have he : 0 < finiteEvidence (fun _ => 1) (readsLikelihood run [partialPair, mirroredPair]) := by
    simp [finiteEvidence, L, mul_pos ht hu]
  have first : IsMaxOn (posterior (fun _ => 1) run [partialPair, mirroredPair]) Set.univ true :=
    (isMaxOn_posterior_iff _ _ _ he _).2 (isMaxOn_iff.mpr (by simp [L]))
  have supp (a : Bool) : ∀ r ∈ [partialPair, mirroredPair], 0 < pairLikelihood run r a := by
    cases a <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    · exact ⟨hu, ht⟩
    · exact ⟨ht, hu⟩
  have hw : secondWeight partialPair true true = 1 / 2 := by
    change x / (x + x) = 1 / 2
    field_simp [hx.ne']; ring
  have order : secondScore (fun _ => 1) run [partialPair, mirroredPair] true true <
      secondScore (fun _ => 1) run [partialPair, mirroredPair] true false := by
    rw [secondScore_eq (fun _ => 1) run _ true true zero_lt_one (supp true),
      secondScore_eq (fun _ => 1) run _ true false zero_lt_one (supp false), WithBot.coe_lt_coe]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw, Real.log_one,
      zero_add]
    change 1 / 2 * x + 1 * 0 + (Real.log (insertFrequency run 150) + 0) <
      1 * 0 + 1 * x + (0 + Real.log (insertFrequency run 150))
    linarith
  refine ⟨⟨he, first, isMaxOn_iff.mpr ?_⟩, fun h => ?_⟩
  · intro b _
    cases b
    · exact le_rfl
    · exact order.le
  · exact order.not_ge (isMaxOn_iff.mp h.2.2 false (Set.mem_univ _))

-- Two equal gain-zero alignments have a well-defined zero share; even then a zero prior is
-- impossible, whereas an allele with prior 1/2 gets its negative log prior, not zero.
private def emptyPair : ReadPair Bool where
  left := ⟨0, Fin.elim0, Fin.elim0⟩
  right := ⟨0, Fin.elim0, Fin.elim0⟩
  insertSize := 150
  alignment _ := some (Fin.elim0, Fin.elim0)

example : secondWeight emptyPair true false = 0 ∧
    secondScore (fun _ : Bool => 0) run [] true false = ⊥ ∧
    secondScore (fun _ : Bool => 1 / 2) run [] true false < ↑(0 : ℝ) := by
  have hg (a : Bool) : sequenceGain emptyPair a = 0 := by
    let L : ℝ := ∏ i : Fin 0, emission i.elim0 i.elim0 i.elim0
    have hL : L = 1 := by simp [L]
    change (if 0 < L * L then Real.log (L * L) - Real.log (unalignedPenalty 0 0) else 0) = 0
    simp [hL, unalignedPenalty]
  have ha (a : Bool) : (emptyPair.alignment a).isSome = true := rfl
  refine ⟨by simp [secondWeight, ha, hg], by simp [secondScore], ?_⟩
  rw [secondScore_eq _ _ _ _ _ (by norm_num) (by simp), WithBot.coe_lt_coe]
  simpa using Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)

-- An empty calibration run assigns zero evidence to two aligned candidates, not a uniform law.
example (a : Bool) : posterior prior [] [pair] a = 0 := by
  cases a <;> simp [posterior, finitePosterior, readsLikelihood_eq_prod, pairLikelihood, pair,
    insertFrequency]

private def q0Pair : ReadPair Bool where
  left := oneBase 0 0
  right := oneBase 1 20
  insertSize := 150
  alignment _ := some (fun _ => 0, fun _ => 1)

-- Both alleles have prior 1/2 and both align; the insert was observed. A Q0 match is
-- impossible under either allele, so even a tie cannot justify a call in either pass.
example : ¬ ∃ w a : Bool, IsAlleleCall (fun _ => 1 / 2) run [q0Pair] w a := by
  have hz (a : Bool) : pairLikelihood run q0Pair a = 0 := by
    change (∏ _ : Fin 1, emission 0 0 0) * (∏ _ : Fin 1, emission 20 1 1) *
      insertFrequency run 150 = 0
    norm_num [emission_eq, phredErrorProb]
  have he : finiteEvidence (fun _ => 1 / 2) (readsLikelihood run [q0Pair]) = 0 := by
    norm_num [finiteEvidence, readsLikelihood_eq_prod, hz]
  rintro ⟨w, a, h⟩
  exact (not_lt_of_ge he.le) h.1

-- Zero evidence at the lower quality needs no premise. All candidates match at both qualities.
example (w : Bool) :
    finitePosterior (fun _ => 1) (fun _ => emission 0 0 0) w ≤
      finitePosterior (fun _ => 1) (fun _ => emission 10 0 0) w :=
  posterior_match_mono (fun _ => zero_le_one) (fun _ => 0) 0 rfl (by norm_num)

-- With no reads, a normalized prior is unchanged.
example (a : Bool) : posterior prior run [] a = prior a := by
  cases a <;> norm_num [posterior, finitePosterior, finiteEvidence, readsLikelihood_eq_prod,
    Fintype.sum_bool, prior]

end DomainsTest.Biology.Immunology.HLAReadLikelihood
