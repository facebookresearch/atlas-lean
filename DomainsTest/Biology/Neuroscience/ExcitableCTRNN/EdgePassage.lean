/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.ExcitableCTRNN.EdgePassage
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests at `δ = 1/4` on the cyclic graph `0 → 1 → 2 → 0`, which has no loops,
opposite edges or transitive directed triangles. Weights are `(1,0,3/8,-5/8)`, threshold `1/2`
and ramp parameter `1/32`. -/

namespace DomainsTest.Biology.Neuroscience.ExcitableCTRNN

open Domains.Biology.Neuroscience.ExcitableCTRNN Set Filter Topology

private def cycle : Digraph (Fin 3) := ⟨fun i j ↦ j = i + 1⟩

private instance : DecidableRel cycle.Adj := fun i j ↦ inferInstanceAs (Decidable (j = i + 1))

private theorem allowed : Admissible cycle := by
  constructor
  · decide
  · decide
  · decide

private theorem cycle_column : column cycle (1 / 4) 0 = ![1, 3 / 8, -(5 / 8)] := by
  funext i
  fin_cases i <;> norm_num [column, weight, graphWeight, cycle, Fin.reduceFinMk]

private theorem cycle_equilibrium : field cycle (1 / 4) (column cycle (1 / 4) 0) = 0 :=
  field_column allowed (by norm_num) (by norm_num) 0

private theorem kick_vector : kick cycle (1 / 4) 0 1 = ![1, 19 / 32, -(5 / 8)] := by
  funext i
  fin_cases i <;> norm_num [kick, cycle_column]

private theorem kick_velocity : field cycle (1 / 4) (kick cycle (1 / 4) 0 1) =
    ![-(5 / 8), 25 / 32, 3 / 8] := by
  rw [kick_vector]
  funext i
  fin_cases i <;>
    norm_num [field_apply, weight, graphWeight, cycle, activation_eq, Fin.sum_univ_succ,
      Fin.reduceFinMk]

example : activation (1 / 4) (7 / 16) = 0 ∧ activation (1 / 4) (1 / 2) = 1 / 2 ∧
    activation (1 / 4) (9 / 16) = 1 := by norm_num [activation_eq]

example : ∀ s ∈ Icc (7 / 16 : ℝ) (9 / 16),
    field cycle (1 / 4) (![s, 9 / 16, 7 / 16]) 0 ≤ -(1 / 16) ∧
    7 / 16 ≤ field cycle (1 / 4) (![s, 9 / 16, 7 / 16]) 1 ∧
    field cycle (1 / 4) (![s, 9 / 16, 7 / 16]) 2 ≤ -(1 / 16) := by
  intro s hs
  have h := passage_drift allowed (δ := 1 / 4) (k := 0) (l := 1) (by norm_num) (by norm_num)
    (by decide) (![s, 9 / 16, 7 / 16]) (by norm_num) (by intro j; fin_cases j <;> norm_num)
  have h₀ := h.2.1 (by norm_num; linarith [hs.1])
  have h₁ := h.2.2.1
  have h₂ := h.2.2.2 2 (by decide) (by decide)
  norm_num at h₀ h₁ h₂ ⊢
  exact ⟨h₀, h₁, h₂⟩

example : ∃ y : ℝ → Fin 3 → ℝ, y 0 = ![1, 19 / 32, -(5 / 8)] ∧
    IsIntegralCurveOn y (fun _ ↦ field cycle (1 / 4)) (Ici 0) ∧
    Tendsto (fun t ↦ WithLp.toLp 2 (y t)) atTop (𝓝 (WithLp.toLp 2 (column cycle (1 / 4) 1))) := by
  obtain ⟨y, h₀, _, hy, hlim, _⟩ := exists_edge_passage allowed (δ := 1 / 4) (k := 0) (l := 1)
    (by norm_num) (by norm_num) (by decide)
  exact ⟨y, h₀.trans kick_vector, hy, hlim⟩

/-- At `δ=1/4` the paper's boundary kick is outside the **open** Euclidean ball on the directed
three-cycle; the interior construction uses `7/32` instead. -/
private theorem boundary_outside :
    WithLp.toLp 2 (column cycle (1 / 4) 0 + Pi.single 1 (1 / 4 : ℝ)) ∉
      Metric.ball (WithLp.toLp 2 (column cycle (1 / 4) 0)) (1 / 4) := by
  rw [Metric.mem_ball, dist_eq_norm, ← WithLp.toLp_sub, add_sub_cancel_left,
    PiLp.toLp_single, PiLp.norm_single]
  norm_num

example : ¬ Admissible (⟨fun i j : Fin 3 ↦ i < j⟩ : Digraph (Fin 3)) :=
  fun h ↦ h.triangle (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)

example : ¬ Admissible (⟨fun i j : Fin 2 ↦ i ≠ j⟩ : Digraph (Fin 2)) :=
  fun h ↦ h.opposite (i := 0) (j := 1) (by decide) (by decide)

example : ¬ Admissible (⟨fun _ _ : Fin 1 ↦ True⟩ : Digraph (Fin 1)) := fun h ↦ h.loop 0 trivial

example : column (⟨fun _ _ : Fin 1 ↦ False⟩ : Digraph (Fin 1)) (1 / 4) 0 0 = 1 := by
  norm_num [column, weight, graphWeight]

private theorem cycle_stable_perturbation :
    let c := column cycle (1 / 4) 0
    let x := c + Pi.single 2 (1 / 64 : ℝ)
    ∃ y : ℝ → Fin 3 → ℝ, y 0 = x ∧ IsIntegralCurveOn y (fun _ ↦ field cycle (1 / 4)) (Ici 0) ∧
      ∀ t, 0 ≤ t → dist (WithLp.toLp 2 (y t)) (WithLp.toLp 2 c) = Real.exp (-t) * (1 / 64) := by
  dsimp only
  have hdist : dist (WithLp.toLp 2 (column cycle (1 / 4) 0 + Pi.single 2 (1 / 64 : ℝ)))
      (WithLp.toLp 2 (column cycle (1 / 4) 0)) = 1 / 64 := by
    rw [dist_eq_norm, ← WithLp.toLp_sub, add_sub_cancel_left, PiLp.toLp_single, PiLp.norm_single]
    norm_num
  obtain ⟨⟨y, hy, hc⟩, hs⟩ := column_exponentially_stable allowed (δ := 1 / 4) (by norm_num)
    (by norm_num) 0 _ (by rw [Metric.mem_ball, hdist]; norm_num)
  exact ⟨y, hy, hc, fun t ht ↦ (hs y hy hc t ht).trans (by rw [hdist])⟩

private def arrow : Digraph (Fin 3) := ⟨fun i j ↦ i = 0 ∧ j = 1⟩

-- A single edge and an isolated vertex distinguish all four graph weights. In particular
-- `wt` is a baseline that is replaced, not added a second time, on an edge or the diagonal.
example (s t p m : ℝ) : graphWeight arrow s t p m 0 0 = s ∧
    graphWeight arrow s t p m 2 0 = t ∧ graphWeight arrow s t p m 1 0 = p ∧
    graphWeight arrow s t p m 0 1 = m := by
  norm_num [graphWeight, arrow]

example : rampActivation (1 / 4) 1 (5 / 4) = 3 / 4 ∧
    rampActivation (1 / 2) 1 (5 / 4) = 5 / 8 ∧ rampActivation (1 / 4) (5 / 4) (5 / 4) = 1 / 2 ∧
    rampActivation (1 / 4) 1 (1 / 2) = 0 ∧ rampActivation (1 / 4) 1 (3 / 2) = 1 := by
  norm_num [rampActivation]

-- Nonzero disconnected weight and nonzero input at a nonspecialized parameter point.
example : networkField (graphWeight arrow 2 3 5 (-7)) (rampActivation (1 / 4) 1)
    ![1, -1, 2] ![1, 2, 0] = ![-6, 3 / 2, 13 / 2] := by
  funext i
  fin_cases i <;> norm_num [networkField, graphWeight, rampActivation, arrow, Fin.sum_univ_succ]

-- The client may choose its own activation and weight matrix without rebuilding a CTRNN field.
example : networkField (fun _ _ : Fin 2 ↦ 1) (fun x ↦ x ^ 2) 0 ![1, 2] = ![4, 3] := by
  funext i
  fin_cases i <;> norm_num [networkField, Fin.sum_univ_succ]

example {V : Type*} [Fintype V] (G : Digraph V) (δ : ℝ) :
    field G δ = networkField (graphWeight G 1 0 (1 / 2 - δ / 2) (-1 / 2 - δ / 2))
      (rampActivation (δ / 8) (1 / 2)) 0 := rfl

-- Existing named arguments remain usable at the specialized API.
example (δ x : ℝ) : activation (δ := δ) (x := x) = rampActivation (δ / 8) (1 / 2) x := rfl

example (δ : ℝ) (y : Fin 3 → ℝ) :
    field (G := arrow) (δ := δ) (i := 0) (y := y) =
      -y 0 + ∑ j, weight (G := arrow) (δ := δ) (j := j) (i := 0) * activation δ (y j) :=
  field_apply arrow δ y 0

example (δ : ℝ) : ∃ K, LipschitzWith K (field cycle δ) := field_lipschitz cycle δ

end DomainsTest.Biology.Neuroscience.ExcitableCTRNN
