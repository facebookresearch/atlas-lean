/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.KargerSteinSuccess

/-! # FastCut success-probability checks -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Karger

open scoped ENNReal

-- The path `0 - 1 - 2` with the edge `(0, 1)` of weight two: its minimum cut `{2}` has weight one.
private def path3 : State ℕ := ⟨List.range 3, [(0, 1), (0, 1), (1, 2)]⟩

private theorem path3_valid : path3.Valid := by
  constructor
  · decide
  · simp [path3]

private def cut2 (v : ℕ) : Bool := decide (v = 2)

private theorem path3_minCut : IsMinCut path3 1 := by
  refine ⟨⟨cut2, ⟨⟨2, by decide, rfl⟩, ⟨0, by decide, rfl⟩⟩, rfl⟩, fun Y hY => ?_⟩
  obtain ⟨⟨v, hv, hv'⟩, ⟨w, hw, hw'⟩⟩ := hY
  have hv3 : v < 3 := List.mem_range.1 hv
  have hw3 : w < 3 := List.mem_range.1 hw
  simp only [cutSize, path3]
  cases h0 : Y 0 <;> cases h1 : Y 1 <;> cases h2 : Y 2 <;> interval_cases v <;>
    interval_cases w <;> simp_all

-- Exact value: the single contraction picks a copy of `(0, 1)` with probability `2 / 3`, which
-- leaves the cut `{2}`; picking `(1, 2)` leaves the weight-two cut `{0}`.
example : (fastCut path3 path3_valid).toOuterMeasure {Y | cutSize path3.edges Y = 1} = 2 / 3 := by
  have hE : path3.edges ≠ [] := by decide
  have hsmall : path3.verts.length < 7 := by decide
  rw [fastCut.eq_def, dite_eq_right hE, dite_eq_left hsmall, PMF.toOuterMeasure_map_apply]
  change (contractSteps 1 path3).toOuterMeasure _ = _
  rw [contractSteps, dite_eq_left (by decide), PMF.toOuterMeasure_bind_apply]
  simp_rw [contractSteps, PMF.pure_map, PMF.toOuterMeasure_pure_apply]
  rw [tsum_eq_sum (s := {(0, 1), (1, 2)}) fun e he => by
    have : e ∉ path3.edges := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      simp [path3]
      tauto
    rw [drawEdge_apply, List.count_eq_zero_of_not_mem this]
    simp]
  rw [Finset.sum_pair (by decide), drawEdge_apply, drawEdge_apply]
  have h01 : cutSize path3.edges
      (terminalCut (contract path3 (0, 1)) ∘ (id ∘ rename (0, 1).2 (0, 1).1)) = 1 := by decide
  have h12 : cutSize path3.edges
      (terminalCut (contract path3 (1, 2)) ∘ (id ∘ rename (1, 2).2 (1, 2).1)) ≠ 1 := by decide
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, h01, h12, ite_true, ite_false]
  norm_num [path3]

-- The theorem's bounds on the path, whose recursion has depth zero.
example : ENNReal.ofReal (2 / (((0 : ℕ) : ℝ) + 30)) ≤
    (fastCut path3 path3_valid).toOuterMeasure {Y | cutSize path3.edges Y = 1} :=
  fastCut_success_probability.2.1 path3 path3_valid 1 0 path3_minCut (by decide)

example : 1 / 2 ≤
    (contractTo (fastCutTarget path3.verts.length) path3).toOuterMeasure {o | cut2 ∘ o.2 = cut2} :=
  fastCut_success_probability.1 path3 path3_valid 1 path3_minCut cut2 rfl

example : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal (c / Real.log 3) ≤
    (fastCut path3 path3_valid).toOuterMeasure {Y | cutSize path3.edges Y = 1} := by
  obtain ⟨c, hc, h⟩ := (fastCut_success_probability (V := ℕ)).2.2.2
  exact ⟨c, hc, by simpa [path3] using h path3 path3_valid 1 path3_minCut⟩

-- Two disjoint edges: the minimum cut `{0, 1}` has weight zero, and the bounds still apply.
private def twoEdges : State ℕ := ⟨List.range 4, [(0, 1), (2, 3)]⟩

private theorem twoEdges_valid : twoEdges.Valid := by
  constructor
  · decide
  · simp [twoEdges]

private theorem twoEdges_minCut : IsMinCut twoEdges 0 :=
  ⟨⟨fun v => decide (v < 2), ⟨⟨0, by decide, rfl⟩, ⟨2, by decide, rfl⟩⟩, rfl⟩,
    fun _ _ => Nat.zero_le _⟩

example : ENNReal.ofReal (2 / (((0 : ℕ) : ℝ) + 30)) ≤
    (fastCut twoEdges twoEdges_valid).toOuterMeasure {Y | cutSize twoEdges.edges Y = 0} :=
  fastCut_success_probability.2.1 twoEdges twoEdges_valid 0 0 twoEdges_minCut (by decide)

-- Seven vertices shrink to six, so the recursion on seven vertices has depth one, within the
-- bound `2 * Nat.log 2 7 + 8 = 12`.
private theorem target_seven : fastCutTarget 7 = 6 := by
  apply (Nat.ceil_eq_iff (by decide : 6 ≠ 0)).2
  have hroot : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h₁ : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h₂ : Real.sqrt 2 ≤ (3 / 2 : ℝ) := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  norm_num only [Nat.reduceSub, Nat.cast_ofNat]
  constructor
  · have h := (lt_div_iff₀ hroot).2 (show (4 : ℝ) * Real.sqrt 2 < 7 by linarith)
    linarith
  · have h := (div_le_iff₀ hroot).2 (show (7 : ℝ) ≤ 5 * Real.sqrt 2 by linarith)
    linarith

example : fastCutTarget^[1] 7 < 7 := by
  rw [Function.iterate_one, target_seven]
  decide

example : fastCutTarget^[12] 7 < 7 := by
  have h := (fastCut_success_probability (V := ℕ)).2.2.1 7
  rwa [(Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num) : Nat.log 2 7 = 2)] at h

end Cslib.Algorithms.Lean.Karger
