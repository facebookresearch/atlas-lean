/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Boundary cases for CliP and three-variant fits of the separate quadratic model. -/

namespace DomainsTest.Biology.CancerGenomics.PenalizedPrevalenceClustering

open Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering
open Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering renaming multiplicity → clipMult
open MathlibExt.Biology.CancerGenomics.Absolute
open scoped NNReal

private def v : Variant := ⟨4, 1, 2, by decide, by decide⟩

-- At purity 1/2, the nearest integer multiplicity is one, and the expected VAF
-- at logit zero is 1/4 (not 1/8). The binomial observation has probability 27/64.
example : expectedVAF (1 / 2) v 0 = 1 / 4 ∧ readLikelihood (1 / 2) v 0 = 27 / 64 := by
  norm_num [expectedVAF, readLikelihood, v, clipMult, mixCopy, Real.sigmoid_zero,
    MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf, round_eq]

-- Two variants at logit zero: the first empirical VAF is 1/4, the second is 1/2.
-- Only the second contributes: 1/2 * 4 * (1/4 - 1/2)^2 / ((1/4)*(3/4)) = 2/3.
example : clipObjective 1 ![v, ⟨4, 2, 2, by decide, by decide⟩] (fun t => 3 * t)
    (fun _ => 0) = 2 / 3 := by
  norm_num [clipObjective, profileTerm, expectedVAF, clipMult, v, mixCopy, Real.sigmoid_zero,
    Fin.sum_univ_two, round_eq]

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

private noncomputable def y : Fin 3 → ℝ := ![0, 1 / 4, 1]
private def a : Fin 3 → ℝ := ![1, 1, 2]

private theorem apos (i : Fin 3) : 0 < a i := by fin_cases i <;> norm_num [a]

-- The unpenalized vector is recovered even with unequal precisions.
example (x : Fin 3 → ℝ) :
    IsMinOn (quadraticObjective a y (fun _ _ => 1) 0) Set.univ x ↔ x = ![0, 1 / 4, 1] :=
  quadraticFit_zero_iff a y apos _ _

-- Full fusion is at the weighted mean 9/16, not the ordinary mean 5/12.
example (x : Fin 3 → ℝ) : IsMinOn (quadraticObjective a y (fun _ _ => 1) 2) Set.univ x ↔
    x = fun _ => 9 / 16 := by
  apply completeFusion_of_bound a y apos _ _ (0 : Fin 3)
  · norm_num [a, y, Fin.sum_univ_three]
  · intro i _; fin_cases i <;> norm_num [a, y]

-- Before complete fusion the tied low cluster has shifted up from its raw mean of zero.
-- The third fit shifts down by twice as much; all three still sum to one.
example : IsMinOn (quadraticObjective (fun _ => 1) ![0, 0, 1] (fun _ _ => 1) (1 / 6))
    Set.univ (![1 / 6, 1 / 6, 2 / 3] : Fin 3 → ℝ) := by
  apply isMinOn_univ_iff.mpr
  intro z
  norm_num [quadraticObjective, fusionPenalty, Fin.sum_univ_three, abs_sub_comm (z 2) (z 0),
    abs_sub_comm (z 2) (z 1), abs_sub_comm (z 1) (z 0)]
  nlinarith only [sq_nonneg (z 0 - 1 / 6), sq_nonneg (z 1 - 1 / 6), sq_nonneg (z 2 - 2 / 3),
    abs_nonneg (z 0 - z 1), neg_le_abs (z 0 - z 2), neg_le_abs (z 1 - z 2)]

-- Disconnected variants need not fuse, however high the tuning parameter is.
example (lam : ℝ≥0) : IsMinOn (quadraticObjective a y (fun _ _ => 0) lam) Set.univ y := by
  have h := (quadraticFit_zero_iff a y apos (fun _ _ => 0) y).mpr rfl
  apply isMinOn_univ_iff.mpr
  intro z
  simpa [quadraticObjective, fusionPenalty] using isMinOn_univ_iff.mp h z

end DomainsTest.Biology.CancerGenomics.PenalizedPrevalenceClustering
