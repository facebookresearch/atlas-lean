/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphColorCosts
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! # The budget of the finite coloring gadget

The sum of the unit constraint costs is at least `4n+3m`. A phasing meets this budget
exactly when every vertex has one selected color and no nonloop edge shares a selected
color between its endpoints. Edge multiplicities are retained throughout.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget

-- Constraint costs are additive under concatenation.
theorem constraintListCost_append (h : ℕ → Bool) (as bs : List PhaseConstraint) :
    constraintListCost h (as ++ bs) = constraintListCost h as + constraintListCost h bs := by
  simp [constraintListCost, List.map_append, List.sum_append]

-- The cost of a list of gadgets is the sum of their costs.
theorem constraintListCost_flatMap {α : Type*} (h : ℕ → Bool)
    (f : α → List PhaseConstraint) (xs : List α) :
    constraintListCost h (xs.flatMap f) = (xs.map fun x => constraintListCost h (f x)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, constraintListCost_append, List.map_cons, List.sum_cons, ih]

-- Separate the vertex and edge contributions.
theorem constraintListCost_constraints (h : ℕ → Bool) (n : ℕ) (es : List (ℕ × ℕ)) :
    constraintListCost h (constraints n es) =
      ((List.range n).map fun v => constraintListCost h (vertexConstraints v)).sum +
        ((nonloops es).map fun e => constraintListCost h (edgeConstraints e)).sum := by
  rw [constraints, constraintListCost_append, constraintListCost_flatMap,
    constraintListCost_flatMap]

private theorem sum_eq_const_iff {α : Type*} (xs : List α) (f : α → ℕ) (k : ℕ) :
    (∀ a ∈ xs, k ≤ f a) →
      ((xs.map f).sum = k * xs.length ↔ ∀ a ∈ xs, f a = k) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro hk
    have ha : k ≤ f a := hk a (by simp)
    have hxs : ∀ b ∈ xs, k ≤ f b := fun b hb => hk b (by simp [hb])
    have hsum : k * xs.length ≤ (xs.map f).sum := by
      have h := List.sum_le_sum (l := xs) (f := fun _ => k) (g := f) hxs
      simpa [List.map_const', List.sum_replicate_nat, Nat.mul_comm] using h
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    constructor
    · intro h
      have heqa : f a = k := by omega
      have heqxs : (xs.map f).sum = k * xs.length := by omega
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact heqa
      · exact (ih hxs).mp heqxs b hb
    · intro h
      have heqa : f a = k := h a (by simp)
      have heqxs : (xs.map f).sum = k * xs.length :=
        (ih hxs).mpr fun b hb => h b (by simp [hb])
      omega

-- All phasings meet the lower bound, including invalid graph endpoint data.
theorem budget_le_constraintListCost (h : ℕ → Bool) (n : ℕ) (es : List (ℕ × ℕ)) :
    4 * n + 3 * (nonloops es).length ≤ constraintListCost h (constraints n es) := by
  rw [constraintListCost_constraints]
  have hv : 4 * n ≤
      ((List.range n).map fun v => constraintListCost h (vertexConstraints v)).sum := by
    have hv := List.sum_le_sum (l := List.range n) (f := fun _ => 4)
      (g := fun v => constraintListCost h (vertexConstraints v)) fun v _ => four_le_vertexCost h v
    simpa [List.map_const', List.sum_replicate_nat, Nat.mul_comm] using hv
  have he : 3 * (nonloops es).length ≤
      ((nonloops es).map fun e => constraintListCost h (edgeConstraints e)).sum := by
    have he := List.sum_le_sum (l := nonloops es) (f := fun _ => 3)
      (g := fun e => constraintListCost h (edgeConstraints e)) fun e _ =>
        three_le_edgeCost h e.1 e.2
    simpa [List.map_const', List.sum_replicate_nat, Nat.mul_comm] using he
  omega

-- A phasing meets the budget exactly when it encodes a proper selection of colors.
theorem constraintListCost_le_budget_iff (h : ℕ → Bool) (n : ℕ) (es : List (ℕ × ℕ)) :
    constraintListCost h (constraints n es) ≤ 4 * n + 3 * (nonloops es).length ↔
      (∀ v < n, IsOneHot h v) ∧
        ∀ e ∈ nonloops es, HasDifferentSelectedColors h e.1 e.2 := by
  rw [constraintListCost_constraints]
  let fv := fun v => constraintListCost h (vertexConstraints v)
  let fe := fun e : ℕ × ℕ => constraintListCost h (edgeConstraints e)
  have hv := sum_eq_const_iff (List.range n) fv 4 fun v _ => four_le_vertexCost h v
  have he := sum_eq_const_iff (nonloops es) fe 3 fun e _ => three_le_edgeCost h e.1 e.2
  have hvl : 4 * n ≤ ((List.range n).map fv).sum := by
    have h := List.sum_le_sum (l := List.range n) (f := fun _ => 4) (g := fv)
      fun v _ => four_le_vertexCost h v
    simpa [List.map_const', List.sum_replicate_nat, Nat.mul_comm] using h
  have hel : 3 * (nonloops es).length ≤ ((nonloops es).map fe).sum := by
    have h := List.sum_le_sum (l := nonloops es) (f := fun _ => 3) (g := fe)
      fun e _ => three_le_edgeCost h e.1 e.2
    simpa [List.map_const', List.sum_replicate_nat, Nat.mul_comm] using h
  dsimp only [fv, fe] at hv he hvl hel
  constructor
  · intro hc
    have hvEq : ((List.range n).map fv).sum = 4 * (List.range n).length := by
      simp only [List.length_range]
      dsimp only [fv]
      omega
    have heEq : ((nonloops es).map fe).sum = 3 * (nonloops es).length := by
      dsimp only [fe]
      omega
    refine ⟨fun v hvn => (vertexCost_eq_four_iff h v).mp ((hv.mp hvEq) v ?_), ?_⟩
    · exact List.mem_range.mpr hvn
    · intro e hee
      exact (edgeCost_eq_three_iff h e.1 e.2).mp ((he.mp heEq) e hee)
  · rintro ⟨hvs, hes⟩
    have hvEq : ((List.range n).map fv).sum = 4 * (List.range n).length :=
      hv.mpr fun v hvn => (vertexCost_eq_four_iff h v).mpr (hvs v (List.mem_range.mp hvn))
    have heEq : ((nonloops es).map fe).sum = 3 * (nonloops es).length :=
      he.mpr fun e hee => (edgeCost_eq_three_iff h e.1 e.2).mpr (hes e hee)
    simp only [List.length_range] at hvEq
    dsimp only [fv, fe] at hvEq heEq
    omega

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
