/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianPathCubicDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianPathUndirectedInstance) :
    hamiltonianPathCubicDec (bitEncode i) = true ↔
      CubicWellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  simp [hamiltonianPathCubicDec, bitDecode_bitEncode]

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

/-- Both instances are cubic: every vertex has degree `3`. -/
private theorem k4_wellFormed : CubicWellFormed k4 := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  have h : ∀ v, (Graph k4).degree v = 3 := by decide
  intro v
  convert h v

private theorem twoK4_wellFormed : CubicWellFormed twoK4 := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  have h : ∀ v, (Graph twoK4).degree v = 3 := by decide
  intro v
  convert h v

/-- The decision problem accepts the complete graph on four vertices, with Hamiltonian path
`0, 1, 2, 3`. -/
example : hamiltonianPathCubicDec (bitEncode k4) = true := by
  have hf : HamiltonianPathUndirectedFeasible k4 := by
    refine ⟨[0, 1, 2, 3], by decide, rfl, by decide, ?_⟩
    intro j h
    have hj : j < 3 := by simp at h; omega
    interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide
  simp [hamiltonianPathCubicDec, bitDecode_bitEncode, k4_wellFormed, hf]

/-- Two disjoint copies of the complete graph on four vertices form a well-formed cubic instance
with no Hamiltonian path, since no edge joins the copies: the decision problem rejects it. -/
example : hamiltonianPathCubicDec (bitEncode twoK4) = false := by
  have hf : ¬ HamiltonianPathUndirectedFeasible twoK4 :=
    not_feasible_of_split _ (fun v => decide ((v : ℕ) < 4)) (by decide) 0 4 (by decide)
  simp [hamiltonianPathCubicDec, bitDecode_bitEncode, twoK4_wellFormed, hf]

/-- The path `0 - 1 - 2` is a well-formed HAMILTONIAN PATH instance with a Hamiltonian path,
but vertex `0` has degree `1`, not `3`: the cubic problem rejects it. -/
example : WellFormed p3 ∧ HamiltonianPathUndirectedFeasible p3 ∧
    hamiltonianPathCubicDec (bitEncode p3) = false := by
  have hf : HamiltonianPathUndirectedFeasible p3 := by
    refine ⟨[0, 1, 2], by decide, rfl, by decide, ?_⟩
    intro j h
    have hj : j < 2 := by simp at h; omega
    interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide
  have hw : ¬ CubicWellFormed p3 := by
    rintro ⟨-, h⟩
    have h0 : (Graph p3).degree 0 = 3 := by convert h 0
    have : (Graph p3).degree 0 = 1 := by decide
    omega
  exact ⟨by unfold WellFormed; decide, hf,
    by simp [hamiltonianPathCubicDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianPathCubicDec [true] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [hamiltonianPathCubicDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic
