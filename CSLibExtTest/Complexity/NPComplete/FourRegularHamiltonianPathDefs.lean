/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FourRegularHamiltonianPathDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.FourRegularHamiltonianPath

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianPathUndirectedInstance) :
    fourRegularHamiltonianPathDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  simp [fourRegularHamiltonianPathDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : HamiltonianPathUndirectedInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The degree of a vertex counts the other vertices listed with it in either orientation. -/
private theorem degree_eq (i : HamiltonianPathUndirectedInstance) (v : Fin i.1)
    [Fintype ((Graph i).neighborSet v)] :
    (Graph i).degree v = (Finset.univ.filter fun w : Fin i.1 =>
      v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ i.2 ∨ ((w : ℕ), (v : ℕ)) ∈ i.2)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [graph_adj]

/-- The complete graph on five vertices. -/
private abbrev k5 : HamiltonianPathUndirectedInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)])

open Classical in
/-- The complete graph on five vertices is `4`-regular and visited in order by `0, 1, 2, 3, 4`:
the decision problem accepts. -/
example : fourRegularHamiltonianPathDec (bitEncode k5) = true := by
  have hreg : (Graph k5).IsRegularOfDegree 4 := by
    intro v
    rw [degree_eq]
    revert v
    decide
  have hw : WellFormed k5 := ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, hreg⟩
  have hf : HamiltonianPathUndirectedFeasible k5 := by
    refine ⟨[0, 1, 2, 3, 4], by decide, rfl, by decide, fun j h => ?_⟩
    have hj : j < 4 := by simp at h; omega
    rw [graph_adj]
    interval_cases j <;> simp
  simp [fourRegularHamiltonianPathDec, bitDecode_bitEncode, hw, hf]

/-- Two disjoint copies of the complete graph on five vertices, on `0, …, 4` and `5, …, 9`. -/
private abbrev twoK5 : HamiltonianPathUndirectedInstance :=
  (10, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (5, 6),
    (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)])

/-- A path never steps between the two copies, so it cannot visit both `0` and `5`. -/
private theorem twoK5_not_feasible : ¬ HamiltonianPathUndirectedFeasible twoK5 := by
  let : DecidableRel (Graph twoK5).Adj := fun u v =>
    decidable_of_iff _ (graph_adj twoK5 u v).symm
  rintro ⟨p, -, hlen, hall, hadj⟩
  have step : ∀ u v : Fin 10, (Graph twoK5).Adj u v → (v.val < 5 ↔ u.val < 5) := by decide
  have side : ∀ j (h : j < p.length), ((p[j]'h).val < 5 ↔ (p[0]'(by omega)).val < 5) := by
    intro j
    induction j with
    | zero => intro h; rfl
    | succ j ih => intro h; rw [← ih (by omega)]; exact step _ _ (hadj j h)
  obtain ⟨j₀, h₀, e₀⟩ := List.getElem_of_mem (hall 0)
  obtain ⟨j₅, h₅, e₅⟩ := List.getElem_of_mem (hall 5)
  have a := side j₀ h₀
  have b := side j₅ h₅
  rw [e₀] at a
  rw [e₅] at b
  simp at a b
  omega

open Classical in
/-- Two disjoint complete graphs on five vertices are `4`-regular, but no path visits both: the
decision problem rejects. -/
example : WellFormed twoK5 ∧ fourRegularHamiltonianPathDec (bitEncode twoK5) = false := by
  have hreg : (Graph twoK5).IsRegularOfDegree 4 := by
    intro v
    rw [degree_eq]
    revert v
    decide
  exact ⟨⟨by unfold HamiltonianPathUndirected.WellFormed; decide, hreg⟩,
    by simp [fourRegularHamiltonianPathDec, bitDecode_bitEncode, twoK5_not_feasible]⟩

/-- The complete graph on four vertices. -/
private abbrev k4 : HamiltonianPathUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

open Classical in
/-- The complete graph on four vertices has the Hamiltonian path `0, 1, 2, 3`, but it is
`3`-regular, not `4`-regular: the decision problem rejects it. -/
example : HamiltonianPathUndirected.WellFormed k4 ∧ HamiltonianPathUndirectedFeasible k4 ∧
    fourRegularHamiltonianPathDec (bitEncode k4) = false := by
  have hw : ¬ WellFormed k4 := by
    intro h
    have := h.2 0
    rw [degree_eq] at this
    revert this
    decide
  have hf : HamiltonianPathUndirectedFeasible k4 := by
    refine ⟨[0, 1, 2, 3], by decide, rfl, by decide, fun j h => ?_⟩
    have hj : j < 3 := by simp at h; omega
    rw [graph_adj]
    interval_cases j <;> simp
  exact ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, hf,
    by simp [fourRegularHamiltonianPathDec, bitDecode_bitEncode, hw]⟩

/-- The empty graph has the empty Hamiltonian path and is vacuously `4`-regular, but the
underlying instance needs at least one vertex. -/
example : HamiltonianPathUndirectedFeasible ((0, []) : HamiltonianPathUndirectedInstance) ∧
    ¬ WellFormed ((0, []) : HamiltonianPathUndirectedInstance) :=
  ⟨⟨[], by simp, rfl, fun v => v.elim0, fun j h => absurd h (by simp)⟩,
    fun h => absurd h.1.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : fourRegularHamiltonianPathDec [true] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [fourRegularHamiltonianPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.FourRegularHamiltonianPath
