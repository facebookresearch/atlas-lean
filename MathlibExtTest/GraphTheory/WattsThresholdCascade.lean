/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.WattsThresholdCascade
import MathlibExt.GameTheory.GraphInfluenceModels
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Watts threshold cascades

The four-vertex path and a separate isolate distinguish local propagation, equality at a
threshold, a genuinely two-neighbor activation and permanent inactivity at degree zero.
-/

namespace WattsCascadeTest

section Compatibility
open MathlibExt.GameTheory.GraphInfluenceModels

-- Giving each incoming neighbor equal weight in the general linear-threshold model reproduces
-- every synchronous Watts round. At an isolate the score is zero and the threshold is positive.
example {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α) [DecidableRel H.Adj]
    (φ : α → Set.Ioc (0 : ℝ) 1) :
    let D : Digraph α := ⟨H.Adj⟩
    ∃ L : LinearThresholdModel D, (∀ u v, L.weight u v = (H.degree v : ℝ)⁻¹) ∧
      ∀ A t, H.wattsCascade φ A t = (thresholdRound D L.toGeneral (fun v ↦ (φ v : ℝ)))^[t] A := by
  intro D
  have inc (v : α) : incoming D v = H.neighborFinset v := by
    ext u; rw [mem_incoming, H.mem_neighborFinset]; exact H.adj_comm u v
  let L : LinearThresholdModel D := {
    weight := fun _ v ↦ (H.degree v : ℝ)⁻¹
    weight_nonneg := fun _ _ ↦ by positivity
    sum_le_one := fun v ↦ by
      rw [inc]; simp only [Finset.sum_const, H.card_neighborFinset_eq_degree, nsmul_eq_mul]
      by_cases h : H.degree v = 0 <;> simp [h] }
  refine ⟨L, fun _ _ ↦ rfl, ?_⟩
  have step : thresholdRound D L.toGeneral (fun v ↦ (φ v : ℝ)) =
      H.neighborQuotaRound (H.wattsQuota φ) := by
    funext A; ext v; rw [mem_thresholdRound]
    have rule := ((H.wattsCascade_update φ A).2.1 0 v).symm
    change (_ ∨ _) ↔ v ∈ H.wattsCascade φ A 1
    refine Iff.trans (or_congr_right ?_) rule
    simp only [LinearThresholdModel.toGeneral, inc, Finset.inter_assoc,
      Finset.sum_const, nsmul_eq_mul, L, Finset.inter_comm A]
    by_cases hz : H.degree v = 0
    · simp [hz, not_le.mpr (φ v).property.1]
    · simp [Nat.pos_of_ne_zero hz, div_eq_mul_inv, SimpleGraph.wattsCascade]
  intro A t; rw [step]; rfl
end Compatibility

private abbrev V := Fin 5
private def forward (u v : V) := u.val + 1 = v.val ∧ v.val < 4
private def G : SimpleGraph V where
  Adj u v := forward u v ∨ forward v u
  symm := ⟨fun _ _ ↦ Or.symm⟩
  loopless := ⟨by intro v; simp [forward]⟩
private instance : DecidableRel G.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val + 1 = v.val ∧ v.val < 4) ∨ (v.val + 1 = u.val ∧ u.val < 4)))
private def degree (v : V) := if v = 4 then 0 else if v = 1 ∨ v = 2 then 2 else 1
private theorem degrees : ∀ v : V, G.degree v = degree v := by decide

private noncomputable def half : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable def hard (v : V) : Set.Ioc (0 : ℝ) 1 :=
  if v = 2 then ⟨2 / 3, by constructor <;> norm_num⟩ else half
private def q (v : V) : ℕ := if v = 2 then 2 else 1

private theorem hardQuota : G.wattsQuota hard = q := by
  funext v; rw [SimpleGraph.wattsQuota, degrees]; fin_cases v <;>
    norm_num [hard, half, q, degree, Nat.ceil_eq_iff]
private theorem softQuota : G.wattsQuota (fun _ ↦ half) = fun _ ↦ 1 := by
  funext v; rw [SimpleGraph.wattsQuota, degrees]; fin_cases v <;>
    norm_num [half, degree, Nat.ceil_eq_iff]

private theorem hardRun (seed : Finset V) (n : ℕ) : G.wattsCascade hard seed n =
    (G.neighborQuotaRound q)^[n] seed := by rw [SimpleGraph.wattsCascade, hardQuota]
private theorem softRun (seed : Finset V) (n : ℕ) : G.wattsCascade (fun _ ↦ half) seed n =
    (G.neighborQuotaRound (fun _ ↦ 1))^[n] seed := by rw [SimpleGraph.wattsCascade, softQuota]

-- Equality at one half is enough, so the wave advances by exactly one edge per round.
example : G.wattsCascade (fun _ ↦ half) {0} 1 = {0, 1} ∧
    G.wattsCascade (fun _ ↦ half) {0} 2 = {0, 1, 2} ∧
    G.wattsCascade (fun _ ↦ half) {0} 3 = {0, 1, 2, 3} := by
  simp only [softRun]; decide

-- Neither seed alone can activate vertex two. Together they do, so the union of the two
-- individual closures need not be the closure of the union. The isolate remains inactive.
example : G.wattsCascade hard {0} 5 = {0, 1} ∧ G.wattsCascade hard {3} 5 = {3} ∧
    G.wattsCascade hard {0, 3} 5 = {0, 1, 2, 3} := by simp only [hardRun]; decide

-- The inactive tail, including the isolated vertex, is the greatest seed-free obstruction.
example : IsGreatest {C : Finset V | Disjoint {0} C ∧ G.IsWattsResistant hard C} {2, 3, 4} := by
  have max := (G.wattsCascade_resistant_obstruction hard {0}).1
  have eq : (G.wattsCascade hard {0} (Fintype.card V))ᶜ = {2, 3, 4} := by rw [hardRun]; decide
  rw [eq] at max; exact max

-- A cluster at internal density exactly 1 - threshold is not resistant.
example : ¬ G.IsWattsResistant (fun _ ↦ half) {1, 2} := by
  intro r
  have h := r 1 (by decide)
  rw [degrees] at h
  have count : (G.neighborFinset 1 ∩ ({1, 2} : Finset V)).card = 1 := by decide
  rw [count] at h; norm_num [degree, half] at h

-- Exactly the singleton isolate obstructs the two endpoint seeds; adding it completes the run.
example : (∀ C : Finset V, G.IsWattsResistant hard C → C.Nonempty →
      (({0, 3, 4} : Finset V) ∩ C).Nonempty) ∧
    (∀ n, 4 ∈ G.wattsCascade hard ({4} : Finset V) n) := by
  have rule := (G.wattsCascade_resistant_obstruction hard {0, 3, 4}).2
  refine ⟨rule.mp (by rw [hardRun]; decide), fun n ↦ ?_⟩
  exact ((G.wattsCascade_update hard {4}).2.2.1 4 (by decide) n).mpr (by decide)

-- The inactive-set computation agrees at intermediate rounds, before the limit is reached.
example : let peel := fun C : Finset V ↦ C.filter (fun v ↦
      G.degree v < (G.neighborFinset v ∩ C).card + q v)
    peel^[1] ({0, 3} : Finset V)ᶜ = {2, 4} ∧ peel^[2] ({0, 3} : Finset V)ᶜ = {4} := by
  intro peel
  have dual (t : ℕ) : (G.wattsCascade hard {0, 3} t)ᶜ = peel^[t] ({0, 3} : Finset V)ᶜ := by
    simpa only [peel, hardQuota] using G.wattsCascade_peeling hard {0, 3} t
  rw [← dual, ← dual]; simp only [hardRun]; decide

-- The vulnerable-walk theorem identifies the first possible activation of the far endpoint.
example : (∃ p : G.Walk 0 3, p.length ≤ 3) ∧ ¬ ∃ p : G.Walk 0 3, p.length ≤ 2 := by
  have vul (v : V) (pos : 0 < G.degree v) : G.degree v ≤ ⌊1 / (half : ℝ)⌋₊ := by
    apply ((G.wattsCascade_update (fun _ ↦ half) {0}).2.2.2 v pos).mp
    rw [softQuota]
  have eq (n : ℕ) := G.wattsCascade_vulnerable_walk_iff (fun _ ↦ half) {0} vul n 3
  have pos : (3 : V) ∈ G.wattsCascade (fun _ ↦ half) {0} 3 := by rw [softRun]; decide
  have neg : (3 : V) ∉ G.wattsCascade (fun _ ↦ half) {0} 2 := by rw [softRun]; decide
  refine ⟨?_, fun ⟨p, h⟩ ↦ neg ((eq 2).mpr ⟨0, by decide, p, h⟩)⟩
  obtain ⟨s, hs, p, h⟩ := (eq 3).mp pos
  obtain rfl : s = 0 := Finset.mem_singleton.mp hs
  exact ⟨p, h⟩

-- A fair schedule may wait for any prescribed number of ticks. It reaches the synchronous
-- final set but need not do so within the number of vertices measured in clock ticks.
example (delay : ℕ) : ∃ B : ℕ → Finset V, B delay = {0} ∧
    (∀ t, B t ⊆ B (t + 1)) ∧
    (∀ t, B (t + 1) ⊆ G.neighborQuotaRound (fun _ ↦ 1) (B t)) ∧
    (∀ t v, v ∈ G.neighborQuotaRound (fun _ ↦ 1) (B t) → ∃ s ≥ t, v ∈ B s) ∧
    ∃ t, ∀ s ≥ t, B s = {0, 1, 2, 3} := by
  let A := G.wattsCascade (fun _ ↦ half) {0}
  let B (t : ℕ) := A (t - delay)
  have monoA : Monotone A := (G.wattsCascade_stabilizes (fun _ ↦ half) {0}).1
  have next (t : ℕ) : G.neighborQuotaRound (G.wattsQuota (fun _ ↦ half)) (A t) = A (t + 1) :=
    (Function.iterate_succ_apply' ..).symm
  have grow (t : ℕ) : B t ⊆ B (t + 1) := monoA (by omega : t - delay ≤ t + 1 - delay)
  have legal (t : ℕ) : B (t + 1) ⊆ G.neighborQuotaRound (G.wattsQuota (fun _ ↦ half)) (B t) := by
    change A (t + 1 - delay) ⊆ G.neighborQuotaRound _ (A (t - delay))
    rw [next]; exact monoA (by omega)
  have fair (t : ℕ) (v : V) (h : v ∈ G.neighborQuotaRound (G.wattsQuota (fun _ ↦ half)) (B t)) :
      ∃ s ≥ t, v ∈ B s := by
    refine ⟨t - delay + 1 + delay, by omega, ?_⟩
    simpa only [B, Nat.add_sub_cancel, next] using h
  have lim := G.wattsCascade_fair_limit (fun _ ↦ half) {0} B
    (by simp [B, A, SimpleGraph.wattsCascade]) grow legal fair
  have atEnd : A (Fintype.card V) = {0, 1, 2, 3} := by
    change G.wattsCascade _ _ _ = _; rw [softRun]; decide
  refine ⟨B, by simp [A, B, SimpleGraph.wattsCascade], grow,
    softQuota ▸ legal, softQuota ▸ fair, ?_⟩
  obtain ⟨t, ht⟩ := lim; exact ⟨t, fun s hs ↦ (ht s hs).trans atEnd⟩

end WattsCascadeTest
