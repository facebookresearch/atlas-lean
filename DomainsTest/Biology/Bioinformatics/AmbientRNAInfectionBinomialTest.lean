/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.AmbientRNAInfectionBinomialTest
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# A fitted two-gene cell

Only the barcode with counts `(2, 1)` is empty; the one with exactly 50 counts is excluded.
The cell `(1, 2)` fits equally much ambient RNA and cellular RNA. Its null viral probability
is `1/6`, not its ambient viral share `1/3`. The strict call at level `1/216` has threshold `2`.
Under the independent-count model with own success probability `1/2`, its sensitivity is `1/72`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.AmbientRNAInfectionBinomialTest

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.Bioinformatics.AmbientRNAInfectionBinomialTest
open Domains.Biology.Omics.AmbientInfectionCalling
open Convexity.StdSimplex (normalizeWeightsOrZero_eq_div)
open MathlibExt.Biology.CancerGenomics.DetectionPower (binomPmf)
open scoped NNReal unitInterval

private def batch : Fin 2 → Fin 2 → ℕ := ![![2, 1], ![0, 50]]
private def programs : Fin 1 → Fin 2 → ℝ≥0 := fun _ => ![0, 4]
private def counts : Fin 2 → ℕ := ![1, 2]

example : emptyBarcodes batch univ 50 = {0} := by decide

private theorem profile : ambientProfile batch univ 50 = ![2 / 3, 1 / 3] := by
  have h₀ : ambientCount batch univ 50 0 = 2 := by decide
  have h₁ : ambientCount batch univ 50 1 = 1 := by decide
  funext j
  fin_cases j <;> rw [ambientProfile_eq_div, Fin.sum_univ_two] <;> norm_num [h₀, h₁]

private noncomputable def rows : Option (Fin 1) → Fin 2 → ℝ
  | none => ![2 / 3, 1 / 3]
  | some _ => ![0, 1]

private theorem fittedRows :
    augmentedPrograms (fun k j => (programs k j : ℝ)) (ambientProfile batch univ 50) = rows := by
  rw [profile]
  funext o j
  cases o <;> fin_cases j <;>
    norm_num [augmentedPrograms, normalizeWeightsOrZero_eq_div, programs, rows, Fin.sum_univ_two]

private noncomputable def fit : CellFit batch univ programs counts := by
  refine ⟨fun _ => 3 / 2, ?_⟩
  rw [fittedRows]
  refine ⟨fun _ => by norm_num, fun v _ => ?_⟩
  have h : Domains.Biology.Omics.ConsensusNMF.residual rows (fun j => (counts j : ℝ))
      (fun _ => 3 / 2) = 0 := by
    norm_num [Domains.Biology.Omics.ConsensusNMF.residual,
      Cslib.Bioinformatics.MutationalSignatures.ARDNMF.recon, Fin.sum_univ_two, Fintype.sum_option,
      Fintype.sum_unique, rows, counts]
  simp only [Set.mem_ofPred_eq, h]
  exact sum_nonneg fun _ _ => sq_nonneg _

private theorem depth : ∑ j, counts j = 3 := by decide

private theorem fraction : ambientFraction fit.val = 1 / 2 := by
  change ambientFraction (fun _ : Option (Fin 1) => (3 / 2 : ℝ)) = 1 / 2
  norm_num [ambientFraction, normalizeWeightsOrZero_eq_div, Fintype.sum_option, Fintype.sum_unique]

private theorem share : viralShare batch univ 50 {1} = 1 / 3 := by
  rw [viralShare, sum_singleton, profile]
  rfl

private theorem fittedProb : (fit.nullProbability {1} : ℝ) = 1 / 6 := by
  change viralShare batch univ 50 {1} * ambientFraction fit.val = 1 / 6
  rw [share, fraction]
  norm_num

private theorem threshold : infectionThreshold 3 (1 / 6) (1 / 216) = 2 := by
  apply (isLeast_infectionThreshold (by norm_num) (by norm_num) (by norm_num)).unique
  refine ⟨?_, ?_⟩
  · change binomTail 3 3 (1 / 6) ≤ 1 / 216
    norm_num [binomTail]
  · intro k hk
    change binomTail 3 (k + 1) (1 / 6) ≤ 1 / 216 at hk
    by_contra! h
    interval_cases k <;> norm_num [binomTail,
      show Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
      show Icc 2 3 = ({2, 3} : Finset ℕ) by decide, Nat.choose] at hk

-- The attained null tail is allowed; a count equal to the cutoff is not a call.
example : ¬ IsInfectedCall (∑ j, counts j) (viralShare batch univ 50 {1}) (ambientFraction fit.val)
      (1 / 216) 2 ∧
    IsInfectedCall (∑ j, counts j) (viralShare batch univ 50 {1}) (ambientFraction fit.val)
      (1 / 216) 3 := by
  rw [depth, share, fraction]
  simp only [IsInfectedCall, show (1 / 3 : ℝ) * (1 / 2) = 1 / 6 by norm_num, threshold]
  decide

example : (binomial 3 (fit.nullProbability {1})).real
    {y | IsInfectedCall 3 (viralShare batch univ 50 {1}) (ambientFraction fit.val) (1 / 216) y} ≤
      1 / 216 := by
  have h := (fit.nullCalibration {1} (f := 1 / 216) (by norm_num) HasLaw.id).2
  simpa only [depth, id_eq] using h

private theorem ceilCount : ambientReads 3 (ambientFraction fit.val) = 2 := by
  rw [fraction, ambientReads, Nat.ceil_eq_iff (by norm_num)]
  norm_num

-- Under an actual product law, one own trial and two ambient trials have to succeed.
example :
    let μ₁ := binomial 1 (⟨1 / 2, by norm_num, by norm_num⟩ : I)
    let μ₂ := binomial 2 (fit.nullProbability {1})
    (μ₁.prod μ₂).real {w | IsInfectedCall 3 (viralShare batch univ 50 {1})
      (ambientFraction fit.val) (1 / 216) (w.1 + w.2)} = 1 / 72 := by
  let pCell : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ₁ := binomial 1 pCell
  let μ₂ := binomial 2 (fit.nullProbability {1})
  have h₁ : HasLaw Prod.fst μ₁ (μ₁.prod μ₂) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have h₂ : HasLaw Prod.snd μ₂ (μ₁.prod μ₂) :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have h := fit.infectedCall_eq_sum {1} pCell (1 / 216)
    (own := Prod.fst) (ambient := Prod.snd) (μ := μ₁.prod μ₂)
    (by simpa only [depth, ceilCount] using h₁) (by simpa only [depth, ceilCount] using h₂)
    (indepFun_prod measurable_id measurable_id)
  dsimp only at h ⊢
  rw [depth, ceilCount, fittedProb, threshold] at h
  rw [h]
  norm_num [sum_range_succ, binomPmf, pCell, fittedProb, Nat.choose]

end DomainsTest.Biology.Bioinformatics.AmbientRNAInfectionBinomialTest
