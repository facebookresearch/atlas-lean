/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.PerturbSeq
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Batteries.Tactic.Lint

/-! # Cancellation, recovery through an intermediate gene, and the two observation families -/

open Domains.Biology.Omics.PerturbSeq Matrix Relation MeasureTheory ProbabilityTheory

namespace DomainsTest.Biology.Omics.PerturbSeq

/-- The direct coefficient from `0` to `2` is `-1`, cancelling the path through `1`.

Sources: Derived example of Park and Li, arXiv:2601.01830v2, §3, Theorem 1. -/
private def triangle : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; -1, 1, 0]

private theorem triangle_response :
    (1 - triangle)⁻¹ = !![1, 0, 0; 1, 1, 0; 0, 1, 1] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [triangle, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

-- The symbolic path-sum calculation does not depend on the magnitudes or signs of the
-- coefficients or of the guide shift. In particular `c = -(b * a)` cancels the entire shift.
example (a b c τ : ℝ) (hc : c = -(b * a)) :
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; a, 0, 0; c, b, 0]
    (1 - B)⁻¹ 2 0 * τ = 0 := by
  dsimp only
  have h : ((1 - !![0, 0, 0; a, 0, 0; c, b, 0])⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 0, 0; a, 1, 0; c + b * a, b, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    ring
  rw [h, hc]
  simp

-- A nonzero direct coefficient need not give a marginal shift in the final coordinate.
example : triangle 2 0 ≠ 0 ∧ (1 - triangle)⁻¹ 2 0 = 0 ∧
    TransGen (fun u v => u ≠ v ∧ (1 - triangle)⁻¹ v u ≠ 0) 0 2 := by
  rw [triangle_response]
  refine ⟨by norm_num [triangle], rfl, TransGen.tail (b := (1 : Fin 3)) (.single ?_) ?_⟩ <;>
    exact ⟨by decide, by norm_num⟩

-- Reachability really is recovered from the observations, including in the cancellation case.
example (P : Fin 3 → Measure ℝ) [∀ j, IsProbabilityMeasure (P j)]
    (s : Fin 3 → Option {x : ℝ // 0 < x}) : TransGen (fun u v => u ≠ v ∧
      armZeroProb (P u) triangle (fun ω _ => ω) 0 (s v) (Pi.single u 1) v ≠
        armZeroProb (P u) triangle (fun ω _ => ω) 0 (s v) 0 v) 0 2 := by
  apply (identifiable_ancestry triangle Fin.val (fun i => by simp) ?_
    (fun _ => 1) (fun _ => one_ne_zero) P (fun _ ω _ => ω) (fun _ _ => measurable_id)
    (fun _ => 0) s 0 2).mp
  · exact .single (by norm_num [triangle])
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [triangle] at *

-- Unit mean gives different observable zero masses for Poisson and size-one Gamma mixing.
example : (countLaw none 0).real {0} = Real.exp (-1) := by
  simpa [countLaw] using ProbabilityTheory.poissonMeasure_real_singleton
    (Real.exp 0).toNNReal 0

example : (countLaw (some ⟨1, zero_lt_one⟩) 0).real {0} = 1 / 2 := by
  rw [countLaw, negBinomialMeasure_real_singleton zero_lt_one (Real.exp_pos _).le,
    negBinomialReal_zero]
  norm_num

-- The negative-binomial observation is exactly the gamma mixture at the matching shape and rate.
example (s : {x : ℝ // 0 < x}) (t : ℝ) (k : ℕ) :
    (countLaw (some s) t).real {k} =
      poissonMixtureReal (gammaMeasure s.val (s.val / Real.exp t)) k := by
  rw [countLaw, negBinomialMeasure_real_singleton s.property (Real.exp_pos _).le,
    poissonMixtureReal_gammaMeasure_mean s.property (Real.exp_pos _)]

-- The two models in the overlap witness agree on the actually assigned second-guide arm.
example : twoGeneCounts 0 0 (some true) = twoGeneCounts 1 0 (some true) :=
  noOverlap_same_counts_different_ancestry.1 (some true)

#print axioms Domains.Biology.Omics.PerturbSeq.identifiable_ancestry
#print axioms Domains.Biology.Omics.PerturbSeq.noOverlap_same_counts_different_ancestry
#lint only unusedArguments in Domains.Biology.Omics.PerturbSeq

end DomainsTest.Biology.Omics.PerturbSeq
