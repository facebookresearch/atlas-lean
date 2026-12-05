/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianPathUndirectedInstance) :
    hamiltonianPathUndirectedDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  simp [hamiltonianPathUndirectedDec, bitDecode_bitEncode]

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

/-- The path `0 - 1 - 2`. -/
private abbrev p3 : HamiltonianPathUndirectedInstance := (3, [(0, 1), (1, 2)])

/-- The star with center `0` and leaves `1`, `2`, `3`. -/
private abbrev star : HamiltonianPathUndirectedInstance := (4, [(0, 1), (0, 2), (0, 3)])

/-- The path `0, 1, 2` visits every vertex of `p3` once, along edges. -/
private theorem p3_feasible : HamiltonianPathUndirectedFeasible p3 := by
  refine ⟨[0, 1, 2], by decide, rfl, by decide, ?_⟩
  intro j h
  have hj : j < 2 := by simp at h; omega
  interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide

/-- The decision problem accepts the path `0 - 1 - 2`. -/
example : hamiltonianPathUndirectedDec (bitEncode p3) = true := by
  have hw : WellFormed p3 := by unfold WellFormed; decide
  simp [hamiltonianPathUndirectedDec, bitDecode_bitEncode, hw, p3_feasible]

/-- Every ordering of the four vertices of the star puts two leaves next to each other. -/
private theorem star_infeasible : ¬ HamiltonianPathUndirectedFeasible star := by
  rintro ⟨path, hnd, hlen, -, hadj⟩
  match path, hlen with
  | [a, b, c, d], _ =>
    have h0 := hadj 0 (by simp)
    have h1 := hadj 1 (by simp)
    have h2 := hadj 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
    clear hadj
    revert a b c d
    decide

/-- The star is well formed but has no Hamiltonian path, so it is rejected. -/
example : hamiltonianPathUndirectedDec (bitEncode star) = false := by
  have hw : WellFormed star := by unfold WellFormed; decide
  simp [hamiltonianPathUndirectedDec, bitDecode_bitEncode, hw, star_infeasible]

/-- The path must contain every vertex: the edge `0 - 1` gives a path of two vertices, but the
isolated vertex `2` cannot be reached, so the instance is rejected. -/
example : ([0, 1] : List (Fin 3)).Nodup ∧
    (Graph ((3, [(0, 1)]) : HamiltonianPathUndirectedInstance)).Adj 0 1 ∧
    hamiltonianPathUndirectedDec (bitEncode ((3, [(0, 1)]) : HamiltonianPathUndirectedInstance)) =
      false := by
  refine ⟨by decide, by decide, ?_⟩
  have hf :
      ¬ HamiltonianPathUndirectedFeasible ((3, [(0, 1)]) : HamiltonianPathUndirectedInstance) :=
    not_feasible_of_split _ (fun v => decide ((v : ℕ) = 2)) (by decide) 0 2 (by decide)
  simp [hamiltonianPathUndirectedDec, bitDecode_bitEncode, hf]

/-- With no vertices the empty list is a Hamiltonian path, but well-formedness asks for `0 < n`:
the instance is rejected. -/
example : HamiltonianPathUndirectedFeasible ((0, []) : HamiltonianPathUndirectedInstance) ∧
    hamiltonianPathUndirectedDec (bitEncode ((0, []) : HamiltonianPathUndirectedInstance)) =
      false := by
  refine ⟨⟨[], List.nodup_nil, rfl, fun v => v.elim0, fun j h => by simp at h⟩, ?_⟩
  have hw : ¬ WellFormed ((0, []) : HamiltonianPathUndirectedInstance) := fun h =>
    absurd h.1 (by decide)
  simp [hamiltonianPathUndirectedDec, bitDecode_bitEncode, hw]

/-- The one-vertex path `[0]` is Hamiltonian; the self-loop `(0, 0)` alone makes the instance
malformed. -/
example : HamiltonianPathUndirectedFeasible ((1, [(0, 0)]) : HamiltonianPathUndirectedInstance) ∧
    ¬ WellFormed ((1, [(0, 0)]) : HamiltonianPathUndirectedInstance) :=
  ⟨⟨[0], by decide, rfl, by decide, fun j h => by simp at h⟩, by unfold WellFormed; decide⟩

/-- A repeated edge keeps the Hamiltonian path `0, 1` but makes the instance malformed. -/
example : HamiltonianPathUndirectedFeasible
      ((2, [(0, 1), (0, 1)]) : HamiltonianPathUndirectedInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (0, 1)]) : HamiltonianPathUndirectedInstance) := by
  refine ⟨⟨[0, 1], by decide, rfl, by decide, fun j h => ?_⟩, by unfold WellFormed; decide⟩
  have hj : j = 0 := by simp at h; omega
  subst hj
  simp only [List.getElem_cons_succ, List.getElem_cons_zero]
  decide

/-- An edge listed in both orientations keeps the path `0, 1` but makes the instance malformed. -/
example : HamiltonianPathUndirectedFeasible
      ((2, [(0, 1), (1, 0)]) : HamiltonianPathUndirectedInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)]) : HamiltonianPathUndirectedInstance) := by
  refine ⟨⟨[0, 1], by decide, rfl, by decide, fun j h => ?_⟩, by unfold WellFormed; decide⟩
  have hj : j = 0 := by simp at h; omega
  subst hj
  simp only [List.getElem_cons_succ, List.getElem_cons_zero]
  decide

/-- An edge to the missing vertex `2` is dropped from the graph, so the path `0, 1` survives,
but the instance is malformed. -/
example : HamiltonianPathUndirectedFeasible
      ((2, [(0, 1), (0, 2)]) : HamiltonianPathUndirectedInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (0, 2)]) : HamiltonianPathUndirectedInstance) := by
  refine ⟨⟨[0, 1], by decide, rfl, by decide, fun j h => ?_⟩, by unfold WellFormed; decide⟩
  have hj : j = 0 := by simp at h; omega
  subst hj
  simp only [List.getElem_cons_succ, List.getElem_cons_zero]
  decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianPathUndirectedDec [true] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [hamiltonianPathUndirectedDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
