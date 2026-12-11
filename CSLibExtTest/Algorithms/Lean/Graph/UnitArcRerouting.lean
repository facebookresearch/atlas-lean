/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.UnitArcRerouting

/-! # Boundary clients for fixed-value rerouting -/

namespace Cslib.Algorithms.Lean.UnitArcReroutingTest

open UnitArcRerouting StronglyConnectedComponents

private theorem forward {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {tail head : E → V} {d c f : E → ℤ} (e : E) (h : f e < c e) :
    (residualGraph tail head d c f).Edge (tail e) (head e) :=
  (edge_iff_residualArc ..).mpr ⟨⟨.inl e, by simpa using h⟩, rfl, rfl⟩

private theorem backward {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {tail head : E → V} {d c f : E → ℤ} (e : E) (h : d e < f e) :
    (residualGraph tail head d c f).Edge (head e) (tail e) :=
  (edge_iff_residualArc ..).mpr ⟨⟨.inr e, by simpa using h⟩, rfl, rfl⟩

-- Two parallel labels from 0 to 1, followed by a fixed flow of two to the sink.
-- A fixed arc returns one unit to the source: two units leave it but the value is one.
private def tail (e : Fin 4) : Fin 3 := if e < 2 then 0 else if e = 2 then 1 else 2
private def head (e : Fin 4) : Fin 3 := if e < 2 then 1 else if e = 2 then 2 else 0
private def low (e : Fin 4) : ℤ := if e = 0 then 0 else if e = 2 then 2 else 1
private def cap (e : Fin 4) : ℤ := if e = 0 ∨ e = 3 then 1 else 2
private def initial (e : Fin 4) : ℤ := if e = 0 then 0 else cap e
private def swapped (e : Fin 4) : ℤ := if e = 0 then 1 else low e

private theorem initial_feasible : Feasible tail head low cap 0 2 initial :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem swapped_feasible : Feasible tail head low cap 0 2 swapped :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem initial_net_value : flowValue tail head initial 0 = 1 := by decide

private theorem parallel_switch : ∃ g : Fin 4 → ℤ, Feasible tail head low cap 0 2 g ∧
    flowValue tail head g 0 = 1 ∧ g 0 = 1 ∧ g 1 = 1 := by
  have path : (residualGraph tail head low cap initial).Reachable (head 0) (tail 0) :=
    .single (backward (tail := tail) (head := head) (d := low) (c := cap) (f := initial)
      (1 : Fin 4) (by decide))
  obtain ⟨g, hg, hv, ha⟩ := (increase_unused_iff initial_feasible 0 rfl rfl rfl).mpr path
  have hv' := hv.trans initial_net_value
  have cons := hg.conserve (1 : Fin 3) (by decide) (by decide)
  have fixed₂ := le_antisymm (hg.upper 2) (hg.lower 2)
  change g 2 = 2 at fixed₂
  have sum : netIn tail head g 1 = g 0 + g 1 - g 2 := by
    have h₁ : Finset.univ.filter (fun e => head e = 1) = {0, 1} := by decide
    have h₂ : Finset.univ.filter (fun e => tail e = 1) = {2} := by decide
    simp [netIn, h₁, h₂]
  exact ⟨g, hg, hv', ha, by omega⟩

-- The used decision arc can be reduced only by increasing the other parallel arc.
private theorem parallel_decrease : ∃ g : Fin 4 → ℤ, Feasible tail head low cap 0 2 g ∧
    flowValue tail head g 0 = flowValue tail head swapped 0 ∧ g 0 = 0 := by
  apply (decrease_used_iff swapped_feasible 0 rfl rfl rfl).mpr
  exact .single (forward (tail := tail) (head := head) (d := low) (c := cap) (f := swapped)
    (1 : Fin 4) (by decide))

-- Antiparallel labels at value zero: both forward copies can be increased together.
private theorem antiparallel : ∃ g : Bool → ℤ,
    Feasible id Bool.not (fun _ => 0) (fun _ => 1) false true g ∧
      flowValue id Bool.not g false = 0 ∧ g false = 1 := by
  let f : Bool → ℤ := fun _ => 0
  have hf : Feasible id Bool.not (fun _ => 0) (fun _ => 1) false true f :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  have back := forward (tail := id) (head := Bool.not) (d := fun _ => 0)
    (c := fun _ => 1) (f := f) true (by decide)
  obtain ⟨g, hg, hval, hflip⟩ := (increase_unused_iff hf false rfl rfl rfl).mpr (.single back)
  exact ⟨g, hg, hval.trans (by decide), hflip⟩

-- A self-loop needs a return of length zero, even in a disconnected graph.
private theorem loop_switch : ∃ g : Unit → ℤ,
    Feasible (fun _ => false) (fun _ => false) (fun _ => 0) (fun _ => 1) false true g ∧
      flowValue (fun _ => false) (fun _ => false) g false = 0 ∧ g () = 1 := by
  let f : Unit → ℤ := fun _ => 0
  have hf : Feasible (fun _ => false) (fun _ => false) (fun _ => 0) (fun _ => 1) false true f :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨g, hg, hv, ha⟩ := (increase_unused_iff hf () rfl rfl rfl).mpr .refl
  exact ⟨g, hg, hv.trans (by decide), ha⟩

-- A second parallel label fixed at its positive lower bound has no backward copy.
-- At fixed value one it cannot be lowered to compensate for using the unused unit arc.
private theorem fixed_parallel_no_return :
    ¬(residualGraph (fun _ : Bool => false) (fun _ => true)
      (fun e => if e then 1 else 0) (fun _ => 1) (fun e => if e then 1 else 0)).Reachable
        true false := by
  let lo : Bool → ℤ := fun e => if e then 1 else 0
  have hf : Feasible (fun _ => false) (fun _ => true) lo (fun _ => 1) false true lo :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  intro path
  obtain ⟨g, hg, hv, ha⟩ := (increase_unused_iff hf false rfl rfl rfl).mpr path
  have h₁ : 1 ≤ g true := hg.lower true
  have hval (j : Bool → ℤ) : flowValue (fun _ => false) (fun _ => true) j false =
      j false + j true := by simp [flowValue, netIn, add_comm]
  rw [hval, hval] at hv
  change g false + g true = 0 + 1 at hv
  omega

-- The zero-cost SCC test cannot be extended to a partly used wider arc: its own two
-- copies make both vertices mutually reachable, although the value fixes its flow.
private theorem wide_arc_counterexample :
    let u : Unit → Bool := fun _ => false
    let v : Unit → Bool := fun _ => true
    let d : Unit → ℤ := fun _ => 0
    let c : Unit → ℤ := fun _ => 2
    let f : Unit → ℤ := fun _ => 1
    Feasible u v d c false true f ∧ StronglyConnected (residualGraph u v d c f) false true ∧
      ∀ g, flowValue u v g false = flowValue u v f false → g () = 1 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨?_, ?_⟩, ?_⟩
  · exact .single (forward () (by decide))
  · exact .single (backward () (by decide))
  · intro g h
    simpa [netIn, flowValue] using h

-- Ordinary client of the certified SCC decision interface; no computability promise for
-- the arbitrary finite enumerations chosen by residualGraph is needed for correctness.
private theorem parallel_decision :
    sameComponentB (residualGraph tail head low cap initial) (tail 0) (head 0) = true := by
  apply (sameComponentB_eq_true ..).mpr
  apply (unitArcRerouting initial_feasible 0 rfl rfl).2.2.mp
  exact .single (backward (tail := tail) (head := head) (d := low) (c := cap) (f := initial)
    (1 : Fin 4) (by decide))

-- The two parallel labels have different residual copies: the unused unit arc cannot
-- be its own return. The second label can be decreased only down to its lower bound.
private theorem parallel_copy_signs :
    let cap' := MathlibExt.Combinatorics.Graph.ArcNetwork.MinCostFlow.residualCapacity
      (fun e => (low e : ℝ)) (fun e => (cap e : ℝ)) (fun e => (initial e : ℝ))
    0 < cap' (.inl 0) ∧ ¬0 < cap' (.inr 0) ∧ 0 < cap' (.inr 1) := by
  obtain ⟨hf, hr⟩ := unitArc_residualCopies initial_feasible 0 rfl rfl
  refine ⟨hf.mpr rfl, fun h => (by decide : initial 0 ≠ 1) (hr.mp h), ?_⟩
  apply MathlibExt.Combinatorics.Graph.ArcNetwork.MinCostFlow.reverse_capacity_pos.mpr
  exact_mod_cast (by decide : low 1 < initial 1)

end Cslib.Algorithms.Lean.UnitArcReroutingTest
