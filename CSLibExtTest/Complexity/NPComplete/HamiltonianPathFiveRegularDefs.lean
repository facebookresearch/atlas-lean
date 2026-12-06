/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianPathFiveRegularDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFiveRegular

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance Graph HamiltonianPathUndirectedFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianPathUndirectedInstance) :
    hamiltonianPathFiveRegularDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  simp [hamiltonianPathFiveRegularDec, bitDecode_bitEncode]

private theorem adj_iff (i : HamiltonianPathUndirectedInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

private instance (i : HamiltonianPathUndirectedInstance) : DecidableRel (Graph i).Adj :=
  fun u v => decidable_of_iff _ (adj_iff i u v).symm

/-- A graph whose vertices split into two nonempty sides with no edge between them has no
Hamiltonian path. -/
private theorem not_feasible_of_split (i : HamiltonianPathUndirectedInstance)
    (s : Fin i.1 → Bool) (hs : ∀ u v, (Graph i).Adj u v → s u = s v) (a b : Fin i.1)
    (hab : s a ≠ s b) : ¬ HamiltonianPathUndirectedFeasible i := by
  rintro ⟨path, -, -, hall, hadj⟩
  obtain ⟨ja, hja, ea⟩ := List.getElem_of_mem (hall a)
  obtain ⟨jb, hjb, eb⟩ := List.getElem_of_mem (hall b)
  have h0 : 0 < path.length := by omega
  have key : ∀ j (h : j < path.length), s path[j] = s (path[0]'h0) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro h; rw [← ih (by omega)]; exact (hs _ _ (hadj j h)).symm
  exact hab (by rw [← ea, ← eb, key ja hja, key jb hjb])

/-- The complete graph on six vertices. -/
private abbrev k6 : HamiltonianPathUndirectedInstance :=
  (6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
    (2, 5), (3, 4), (3, 5), (4, 5)])

/-- Two disjoint copies of the complete graph on six vertices. -/
private abbrev twoK6 : HamiltonianPathUndirectedInstance :=
  (12, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
    (2, 5), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 8), (7, 9),
    (7, 10), (7, 11), (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11)])

/-- The complete graph on four vertices. -/
private abbrev k4 : HamiltonianPathUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

/-- Both instances are 5-regular: every vertex has degree `5`. -/
private theorem k6_wellFormed : WellFormed k6 := by
  refine ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, ?_⟩
  have h : ∀ v, (Graph k6).degree v = 5 := by decide
  intro v
  convert h v

private theorem twoK6_wellFormed : WellFormed twoK6 := by
  refine ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, ?_⟩
  have h : ∀ v, (Graph twoK6).degree v = 5 := by decide
  intro v
  convert h v

/-- The decision problem accepts the complete graph on six vertices, with Hamiltonian path
`0, 1, 2, 3, 4, 5`. -/
example : hamiltonianPathFiveRegularDec (bitEncode k6) = true := by
  have hf : HamiltonianPathUndirectedFeasible k6 := by
    refine ⟨[0, 1, 2, 3, 4, 5], by decide, rfl, by decide, ?_⟩
    intro j h
    have hj : j < 5 := by simp at h; omega
    interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide
  simp [hamiltonianPathFiveRegularDec, bitDecode_bitEncode, k6_wellFormed, hf]

/-- Two disjoint copies of the complete graph on six vertices form a well-formed 5-regular
instance with no Hamiltonian path, since no edge joins the copies: the decision problem rejects
it. -/
example : hamiltonianPathFiveRegularDec (bitEncode twoK6) = false := by
  have hf : ¬ HamiltonianPathUndirectedFeasible twoK6 :=
    not_feasible_of_split _ (fun v => decide ((v : ℕ) < 6)) (by decide) 0 6 (by decide)
  simp [hamiltonianPathFiveRegularDec, bitDecode_bitEncode, twoK6_wellFormed, hf]

/-- The complete graph on four vertices is a well-formed HAMILTONIAN PATH instance with a
Hamiltonian path, but it is 3-regular, not 5-regular: the problem rejects it. -/
example : HamiltonianPathUndirected.WellFormed k4 ∧ HamiltonianPathUndirectedFeasible k4 ∧
    hamiltonianPathFiveRegularDec (bitEncode k4) = false := by
  have hf : HamiltonianPathUndirectedFeasible k4 := by
    refine ⟨[0, 1, 2, 3], by decide, rfl, by decide, ?_⟩
    intro j h
    have hj : j < 3 := by simp at h; omega
    interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide
  have hw : ¬ WellFormed k4 := by
    rintro ⟨-, h⟩
    have h0 : (Graph k4).degree 0 = 5 := by convert h 0
    have : (Graph k4).degree 0 = 3 := by decide
    omega
  exact ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, hf,
    by simp [hamiltonianPathFiveRegularDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianPathFiveRegularDec [true] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [hamiltonianPathFiveRegularDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFiveRegular
