/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RegularHamiltonianPathDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.RegularHamiltonianPath

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : HamiltonianPathUndirectedInstance) :
    regularHamiltonianPathDec k (bitEncode i) = true ↔
      WellFormed k i ∧ HamiltonianPathUndirectedFeasible i := by
  simp [regularHamiltonianPathDec, bitDecode_bitEncode]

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

/-- The complete graph on four vertices. -/
private abbrev k4 : HamiltonianPathUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

/-- Two disjoint copies of the complete graph on four vertices. -/
private abbrev twoK4 : HamiltonianPathUndirectedInstance :=
  (8, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7),
    (6, 7)])

/-- The path `0 - 1 - 2`. -/
private abbrev p3 : HamiltonianPathUndirectedInstance := (3, [(0, 1), (1, 2)])

/-- The complete graph on four vertices is 3-regular. -/
private theorem k4_regular : (Graph k4).IsRegularOfDegree 3 := by
  have h : ∀ v, (Graph k4).degree v = 3 := by decide
  intro v
  convert h v

/-- Two disjoint copies of the complete graph on four vertices are 3-regular. -/
private theorem twoK4_regular : (Graph twoK4).IsRegularOfDegree 3 := by
  have h : ∀ v, (Graph twoK4).degree v = 3 := by decide
  intro v
  convert h v

/-- The complete graph on four vertices is 3-regular with Hamiltonian path `0, 1, 2, 3`:
accepted for `k = 3`. -/
example : regularHamiltonianPathDec 3 (bitEncode k4) = true := by
  have hf : HamiltonianPathUndirectedFeasible k4 := by
    refine ⟨[0, 1, 2, 3], by decide, rfl, by decide, ?_⟩
    intro j h
    have hj : j < 3 := by simp at h; omega
    interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide
  have hw : WellFormed 3 k4 :=
    ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, by convert k4_regular⟩
  simp [regularHamiltonianPathDec, bitDecode_bitEncode, hw, hf]

/-- Two disjoint copies of the complete graph on four vertices are 3-regular, but no edge joins
the copies, so there is no Hamiltonian path: rejected for `k = 3`. -/
example : WellFormed 3 twoK4 ∧ regularHamiltonianPathDec 3 (bitEncode twoK4) = false := by
  have hf : ¬ HamiltonianPathUndirectedFeasible twoK4 :=
    not_feasible_of_split _ (fun v => decide ((v : ℕ) < 4)) (by decide) 0 4 (by decide)
  exact ⟨⟨by unfold HamiltonianPathUndirected.WellFormed; decide, by convert twoK4_regular⟩,
    by simp [regularHamiltonianPathDec, bitDecode_bitEncode, hf]⟩

/-- The degree is fixed by `k`: the 3-regular complete graph on four vertices is malformed for
`k = 2`, although it has a Hamiltonian path. -/
example : ¬ WellFormed 2 k4 := by
  rintro ⟨-, h⟩
  have h0 : (Graph k4).degree 0 = 2 := by convert h 0
  have : (Graph k4).degree 0 = 3 := by decide
  omega

/-- The path `0 - 1 - 2` has a Hamiltonian path, but its degrees `1, 2, 1` are not all equal:
malformed for `k = 1` and for `k = 2`. -/
example : HamiltonianPathUndirectedFeasible p3 ∧ ¬ WellFormed 1 p3 ∧ ¬ WellFormed 2 p3 := by
  have hf : HamiltonianPathUndirectedFeasible p3 := by
    refine ⟨[0, 1, 2], by decide, rfl, by decide, ?_⟩
    intro j h
    have hj : j < 2 := by simp at h; omega
    interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide
  have d0 : (Graph p3).degree 0 = 1 := by decide
  have d1 : (Graph p3).degree 1 = 2 := by decide
  refine ⟨hf, ?_, ?_⟩
  · rintro ⟨-, h⟩
    have : (Graph p3).degree 1 = 1 := by convert h 1
    omega
  · rintro ⟨-, h⟩
    have : (Graph p3).degree 0 = 2 := by convert h 0
    omega

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : regularHamiltonianPathDec k [true] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [regularHamiltonianPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.RegularHamiltonianPath
