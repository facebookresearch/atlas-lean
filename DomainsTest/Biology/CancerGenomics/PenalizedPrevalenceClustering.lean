/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Regression and boundary tests for the published CliP model. -/

namespace DomainsTest.Biology.CancerGenomics.PenalizedPrevalenceClustering

open Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering
open Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering renaming multiplicity → clipMult
open MathlibExt.Biology.CancerGenomics.Absolute

private def v : Variant := ⟨4, 1, 2, by decide, by decide⟩

-- At purity 1/2, the nearest integer multiplicity is one, and the expected VAF
-- at logit zero is 1/4 (not 1/8). The binomial observation has probability 27/64.
private theorem vaf_quarter : expectedVAF (1 / 2) v 0 = 1 / 4 := by
  norm_num [expectedVAF, v, clipMult, mixCopy, Real.sigmoid_zero, round_eq]

example : readLikelihood (1 / 2) v 0 (by rw [vaf_quarter]; constructor <;> norm_num) = 27 / 64 := by
  simp only [readLikelihood, vaf_quarter]
  norm_num [v, MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf]

-- With one of two reads variant, eight copies and purity 1/5, multiplicity eight
-- gives VAF 5/4. There can be no domain witness with which to call `readLikelihood`.
private def outOfRange : Variant := ⟨2, 1, 8, by decide, by decide⟩

example : clipMult (1 / 5) outOfRange = 8 ∧ expectedVAF (1 / 5) outOfRange 0 = 5 / 4 ∧
    expectedVAF (1 / 5) outOfRange 0 ∉ Set.Icc 0 1 := by
  norm_num [expectedVAF, clipMult, mixCopy, outOfRange, Real.sigmoid_zero, round_eq, Set.mem_Icc]

-- At the upper endpoint the model is well-defined: both of two reads are variant.
private def endpoint : Variant := ⟨2, 2, 2, by decide, by decide⟩

private theorem endpoint_vaf : expectedVAF (1 / 2) endpoint 0 = 1 := by
  norm_num [expectedVAF, clipMult, endpoint, mixCopy, Real.sigmoid_zero, round_eq]

example : readLikelihood (1 / 2) endpoint 0
    (by rw [endpoint_vaf]; constructor <;> norm_num) = 1 := by
  simp only [readLikelihood, endpoint_vaf]
  norm_num [endpoint, MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf]

-- Two variants at logit zero: the first empirical VAF is 1/4, the second is 1/2.
-- Only the second contributes: 1/2 * 4 * (1/4 - 1/2)^2 / ((1/4)*(3/4)) = 2/3.
example : clipObjective 1 ![v, ⟨4, 2, 2, by decide, by decide⟩] (fun t => 3 * t)
    (fun _ => 0) = 2 / 3 := by
  norm_num [clipObjective, profileTerm, expectedVAF, clipMult, v, mixCopy, Real.sigmoid_zero,
    Fin.sum_univ_two, round_eq]

-- At logits zero and one the fidelity terms cancel in the difference. The two diagonal
-- penalties vanish; the single off-diagonal pair must contribute exactly three.
private theorem unequalLogits_penalty :
    clipObjective 1 ![v, v] (fun t => 3 * t) ![0, 1] -
      clipObjective 1 ![v, v] (fun _ => 0) ![0, 1] = 3 := by
  unfold clipObjective
  norm_num [Fin.sum_univ_two, show Finset.Ici (0 : Fin 2) = {0, 1} by decide,
    show Finset.Ici (1 : Fin 2) = {1} by decide]

private def zeroRead : Variant := ⟨1, 0, 2, by decide, by decide⟩

private theorem singletonVAF (s : ℝ) : expectedVAF 1 zeroRead s = Real.sigmoid s / 2 := by
  norm_num [expectedVAF, clipMult, zeroRead, mixCopy]

private theorem singletonLoss (s : ℝ) :
    clipObjective 1 (fun _ : Fin 1 => zeroRead) (fun _ => 0) (fun _ => s) =
      Real.sigmoid s / (2 - Real.sigmoid s) / 2 := by
  have hp := Real.sigmoid_pos s
  have hu := Real.sigmoid_lt_one s
  simp only [clipObjective, Fin.sum_univ_one, singletonVAF, Finset.sum_const_zero, add_zero]
  simp only [profileTerm, zeroRead, Nat.cast_one, Nat.cast_zero, zero_div, sub_zero, one_mul]
  have h₂ : (2 - s.sigmoid) ≠ 0 := by linarith
  have h₃ : 1 - s.sigmoid / 2 ≠ 0 := by linarith
  field_simp [hp.ne', h₂, h₃]

-- A genuine failure of unconditional existence for the paper's objective: even one
-- positive-depth, zero-variant-read observation admits a strictly better finite logit.
example : ¬ ∃ ω, IsClipFit 1 (fun _ : Fin 1 => zeroRead) (fun _ => 0) ω := by
  rintro ⟨ω, _, _, hm⟩
  let b := ω 0 - 1
  have hd : ∀ _ : Fin 1, expectedVAF 1 zeroRead b ∈ Set.Ioo 0 1 := fun _ => by
    rw [singletonVAF]; exact ⟨by linarith [Real.sigmoid_pos b], by linarith [Real.sigmoid_lt_one b]⟩
  have hle : clipObjective 1 (fun _ : Fin 1 => zeroRead) (fun _ => 0) ω ≤
      clipObjective 1 (fun _ : Fin 1 => zeroRead) (fun _ => 0) (fun _ => b) :=
    hm (show (fun _ : Fin 1 => b) ∈ {z | ∀ i, expectedVAF 1 zeroRead (z i) ∈ Set.Ioo 0 1} from hd)
  have he : ω = fun _ => ω 0 := funext fun i => congrArg ω (Subsingleton.elim i 0)
  rw [he, singletonLoss, singletonLoss] at hle
  have hlt := Real.sigmoid_strictMono (show b < ω 0 by dsimp [b]; linarith)
  have h := (div_le_div_iff₀ (by linarith [Real.sigmoid_lt_one (ω 0)] : 0 < 2 - Real.sigmoid (ω 0))
    (by linarith [Real.sigmoid_lt_one b] : 0 < 2 - Real.sigmoid b)).mp
      (show Real.sigmoid (ω 0) / (2 - Real.sigmoid (ω 0)) ≤ Real.sigmoid b / (2 - Real.sigmoid b)
        by linarith only [hle])
  linarith only [h, hlt]

-- Even the unpenalized one-variant profile is not convex in its logit. Its values at
-- 0, log 4, and log 16 are 1/6, 1/3, and 4/9: the midpoint lies above the chord.
example : ¬ ConvexOn ℝ Set.univ (fun s : ℝ =>
    clipObjective 1 (fun _ : Fin 1 => zeroRead) (fun _ => 0) (fun _ => s)) := by
  intro hc
  have h := hc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * Real.log 4))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [singletonLoss, smul_eq_mul, mul_zero, zero_add] at h
  rw [show 1 / 2 * (2 * Real.log 4) = Real.log 4 by ring] at h
  norm_num [Real.sigmoid_def, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log] at h

end DomainsTest.Biology.CancerGenomics.PenalizedPrevalenceClustering
