/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Optimization.MaxDiversitySoftClustering

/-! # Exact examples and boundary cases for maximum-diversity soft clustering -/

open MathlibExt.Analysis.Optimization.MaxDiversitySoftClustering
open Finset Real
open scoped RealInnerProductSpace

noncomputable section

namespace MaxDiversitySoftClusteringTest

-- One cell per batch. Both clusters have mass one, but the diagonal is over-represented.
private def tilted (k i : Fin 2) : ℝ := if k = i then 3 / 4 else 1 / 4

private theorem tilted_feasible : Feasible (fun _ : Fin 2 => (1 : ℝ))
    (fun _ : Fin 2 => (-1 : ℝ)) tilted := by
  refine ⟨by simp, by simp, fun k i => ?_, fun i => ?_⟩
  · unfold tilted
    split <;> norm_num
  · fin_cases i <;> norm_num [tilted, Fin.sum_univ_two]

private theorem batchSize_id (b : Fin 2) : batchSize id b = 1 := by
  fin_cases b <;> decide +kernel

example : observed id tilted 0 0 = 3 / 4 ∧ expected id tilted 0 0 = 1 / 2 ∧
    observed id tilted 1 0 = 1 / 4 := by
  norm_num [observed, expected, batchSize_id, sum_filter, Fin.sum_univ_two, tilted,
    show (univ : Finset (Fin 2)) = {0, 1} by decide]

example : 0 < diversity id tilted := by
  obtain ⟨hn, he⟩ := diversity_nonneg_eq_zero_iff id (fun k i => (tilted_feasible.pos k i).le)
  apply lt_of_le_of_ne hn
  intro h
  have bad := he.mp h.symm 0 0
  norm_num [observed, expected, batchSize_id, sum_filter, Fin.sum_univ_two, tilted,
    show (univ : Finset (Fin 2)) = {0, 1} by decide] at bad

-- Batch margins (2, 1) differ from cluster margins (7/4, 5/4). Transposing the observed
-- table swaps 1/2 and 1/4; replacing it by the independent table also fails these checks.
example : let b : Fin 3 → Fin 2 := ![0, 0, 1]
    let r : Fin 2 → Fin 3 → ℝ := ![![3/4, 3/4, 1/4], ![1/4, 1/4, 3/4]]
    observed b r 0 1 = 1/2 ∧ observed b r 1 0 = 1/4 ∧ observed b r 0 1 ≠ observed b r 1 0 ∧
      expected b r 0 1 = 5/6 ∧ expected b r 1 0 = 7/12 ∧
      (∑ k, observed b r 0 k) = 2 ∧ (∑ a, expected b r a 1) = 5/4 := by
  have h0 : batchSize (![0, 0, 1] : Fin 3 → Fin 2) 0 = 2 := by decide +kernel
  have h1 : batchSize (![0, 0, 1] : Fin 3 → Fin 2) 1 = 1 := by decide +kernel
  norm_num [observed, expected, Fin.sum_univ_two, Fin.sum_univ_three, sum_filter, h0, h1]

-- Independence with a nonuniform cluster marginal: imposing a uniform marginal would fail.
example : diversity (id : Fin 2 → Fin 2) (fun (k _ : Fin 2) => if k = 0 then 3 / 4 else 1 / 4)
    = 0 := by
  apply (diversity_nonneg_eq_zero_iff _ (R := fun (k _ : Fin 2) => if k = 0 then 3 / 4 else 1 / 4)
    (by intros; split <;> norm_num)).2.mpr
  intro b k
  fin_cases b <;> fin_cases k <;>
    norm_num [observed, expected, batchSize_id, sum_filter, Fin.sum_univ_two,
      show (univ : Finset (Fin 2)) = {0, 1} by decide] <;> decide +kernel

-- One empty batch and a cluster with zero total mass. Neither contributes a spurious penalty.
example : let batch := fun _ : Fin 2 => (0 : Fin 2)
    let R := fun (k _ : Fin 2) => if k = 0 then (1 : ℝ) else 0
    observed batch R 1 0 = 0 ∧ expected batch R 1 0 = 0 ∧
      expected batch R 0 1 = 0 ∧ diversity batch R = 0 := by
  norm_num [observed, expected, batchSize, diversity, sum_filter, Fin.sum_univ_two,
    show (univ : Finset (Fin 2)) = {0, 1} by decide]

-- Antipodal unit vectors: plain cosine distance would give two, squared distance gives four.
-- Disabling diversity leaves distortion + negative entropy, with its original coefficient.
example : objective 3 0 id (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (-1 : ℝ))
    (fun _ _ => (1 / 2 : ℝ)) = 8 + 6 * log (1 / 2) := by
  norm_num [objective, Fin.sum_univ_two, Real.norm_eq_abs]
  ring

-- With positive weights the diversity penalty increases the objective by precisely σθ times KL.
example : let Z := fun _ : Fin 2 => (1 : ℝ)
    let Y := fun _ : Fin 2 => (-1 : ℝ)
    objective 3 2 id Z Y tilted - objective 3 0 id Z Y tilted = 6 * diversity id tilted := by
  dsimp only
  rw [objective_sub_noDiversity]
  norm_num

-- Equal distances, positive frozen counts. The inverse ratio gives 1/5, not 4/5.
example : assignment 2 (frozenCost 2 1 (1 : ℝ) (fun _ : Fin 2 => 1)
    ![2, 1] ![1, 2]) 0 = 1 / 5 := by
  rw [assignment_frozen_eq (by norm_num : (0 : ℝ) < 2) 1 (1 : ℝ) (fun _ : Fin 2 => 1)
    (o := ![2, 1]) (e := ![1, 2]) (by intro k; fin_cases k <;> norm_num)
    (by intro k; fin_cases k <;> norm_num)]
  norm_num [Fin.sum_univ_two, RCLike.inner_apply]

-- An actual boundary competitor: even a vertex loses strictly to the interior optimum.
example : cellObjective 2 (fun _ : Fin 2 => 0) (assignment 2 (fun _ => 0)) <
    cellObjective 2 (fun _ : Fin 2 => 0) ![1, 0] := by
  let c := fun _ : Fin 2 => (0 : ℝ)
  obtain ⟨hle, he⟩ := assignment_minimizes (by norm_num : (0 : ℝ) < 2) c ![1, 0]
    (by intro k; fin_cases k <;> norm_num) (by norm_num [Fin.sum_univ_two])
  refine lt_of_le_of_ne hle fun h => ?_
  have h₁ := congrFun (he.mp h.symm) (1 : Fin 2)
  have hpos := (assignment_feasible 2 c).1 1
  norm_num at h₁
  linarith

-- A zero resultant is possible with positive assignments. Both unit choices attain cost four.
example : let Z : Fin 2 → ℝ := ![1, -1]
    resultant Z (fun _ => 1) = 0 ∧
      (∑ i, (1 : ℝ) * ‖Z i - 1‖ ^ 2) = 4 ∧ (∑ i, (1 : ℝ) * ‖Z i - (-1)‖ ^ 2) = 4 := by
  norm_num [resultant, Fin.sum_univ_two, Real.norm_eq_abs]

-- Changing one weight breaks the tie. The normalized sum selects +1 with cost one, not three.
example : let Z : Fin 2 → ℝ := ![1, -1]
    let r : Fin 2 → ℝ := ![3/4, 1/4]
    NormedSpace.normalize (resultant Z r) = 1 ∧
      (∑ i, r i * ‖Z i - 1‖ ^ 2) = 1 ∧ (∑ i, r i * ‖Z i - (-1)‖ ^ 2) = 3 := by
  norm_num [NormedSpace.normalize, resultant, Fin.sum_univ_two, Real.norm_eq_abs, smul_eq_mul]

open Filter Topology

-- Away from zero temperature the costs differ; at infinite temperature every coordinate is 1/3.
example (k : Fin 3) : Tendsto (fun σ => assignment σ (![2, -1, 4] : Fin 3 → ℝ) k)
    atTop (𝓝 (1/3 : ℝ)) := by
  simpa [one_div] using assignment_tendsto_atTop (![2, -1, 4] : Fin 3 → ℝ) k

-- Unique minimum at the middle coordinate: the entire cold limiting column is (0, 1, 0).
example (k : Fin 3) : Tendsto (fun σ => assignment σ (![2, -1, 4] : Fin 3 → ℝ) k)
    (𝓝[>] 0) (𝓝 ((![0, 1, 0] : Fin 3 → ℝ) k)) := by
  have hs : minimizers (![2, -1, 4] : Fin 3 → ℝ) = {1} := by
    ext j
    fin_cases j <;> norm_num [minimizers, Fin.forall_fin_succ]
  have h := assignment_tendsto_zero_right (![2, -1, 4] : Fin 3 → ℝ) k
  fin_cases k <;> norm_num [hs, Fin.forall_fin_succ] at h ⊢ <;> exact h

-- Two minimizers at a nonzero cost: neither arbitrary tie-breaking nor all-cluster uniformity.
example (k : Fin 3) : Tendsto (fun σ => assignment σ (![2, 1, 1] : Fin 3 → ℝ) k)
    (𝓝[>] 0) (𝓝 ((![0, 1/2, 1/2] : Fin 3 → ℝ) k)) := by
  have hs : minimizers (![2, 1, 1] : Fin 3 → ℝ) = {1, 2} := by
    ext j
    fin_cases j <;> norm_num [minimizers, Fin.forall_fin_succ]
  have h := assignment_tendsto_zero_right (![2, 1, 1] : Fin 3 → ℝ) k
  fin_cases k <;> norm_num [hs, Fin.forall_fin_succ] at h ⊢ <;> exact h

end MaxDiversitySoftClusteringTest
