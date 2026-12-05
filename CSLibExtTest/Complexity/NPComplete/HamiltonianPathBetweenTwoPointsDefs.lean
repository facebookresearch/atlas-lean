/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPointsDefs

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPoints

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianPathBetweenTwoPointsInstance) :
    hamiltonianPathBetweenTwoPointsDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianPathBetweenTwoPointsFeasible i := by
  simp [hamiltonianPathBetweenTwoPointsDec, bitDecode_bitEncode]

private theorem adj_iff (i : HamiltonianPathBetweenTwoPointsInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

private instance (i : HamiltonianPathBetweenTwoPointsInstance) : DecidableRel (Graph i).Adj :=
  fun u v => decidable_of_iff _ (adj_iff i u v).symm

/-- The path `0 - 1 - 2`, from `0` to `2`. -/
private abbrev p3 : HamiltonianPathBetweenTwoPointsInstance := (3, [(0, 1), (1, 2)], 0, 2)

/-- The walk `0, 1, 2` visits every vertex once and runs from `0` to `2`. -/
private theorem p3_feasible : HamiltonianPathBetweenTwoPointsFeasible p3 :=
  ⟨by decide, by decide, .cons (u := 0) (v := 1) (by decide) (.cons (v := 2) (by decide) .nil),
    by unfold SimpleGraph.Walk.IsHamiltonian; decide⟩

/-- The decision problem accepts the path `0 - 1 - 2` with ends `0` and `2`. -/
example : hamiltonianPathBetweenTwoPointsDec (bitEncode p3) = true := by
  have hw : WellFormed p3 := ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, by decide,
    by decide⟩
  simp [hamiltonianPathBetweenTwoPointsDec, bitDecode_bitEncode, hw, p3_feasible]

/-- No condition makes the two ends distinct: on one vertex the empty walk from `0` to `0` is
Hamiltonian, and the decision problem accepts. -/
example : hamiltonianPathBetweenTwoPointsDec
    (bitEncode ((1, [], 0, 0) : HamiltonianPathBetweenTwoPointsInstance)) = true := by
  have hw : WellFormed ((1, [], 0, 0) : HamiltonianPathBetweenTwoPointsInstance) :=
    ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, by decide, by decide⟩
  have hf : HamiltonianPathBetweenTwoPointsFeasible
      ((1, [], 0, 0) : HamiltonianPathBetweenTwoPointsInstance) :=
    ⟨by decide, by decide, .nil, by unfold SimpleGraph.Walk.IsHamiltonian; decide⟩
  simp [hamiltonianPathBetweenTwoPointsDec, bitDecode_bitEncode, hw, hf]

/-- With two vertices and equal ends `0` and `0`, a Hamiltonian walk would have length `1`, so it
would be a loop at `0`: the well-formed instance has no such walk and is rejected. -/
example : hamiltonianPathBetweenTwoPointsDec
    (bitEncode ((2, [(0, 1)], 0, 0) : HamiltonianPathBetweenTwoPointsInstance)) = false := by
  have hw : WellFormed ((2, [(0, 1)], 0, 0) : HamiltonianPathBetweenTwoPointsInstance) :=
    ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, by decide, by decide⟩
  have hf : ¬ HamiltonianPathBetweenTwoPointsFeasible
      ((2, [(0, 1)], 0, 0) : HamiltonianPathBetweenTwoPointsInstance) := by
    rintro ⟨_, _, p, hp⟩
    have hl := hp.length_eq
    simp only [Fintype.card_fin] at hl
    cases p with
    | nil => simp at hl
    | cons h q =>
      cases q with
      | nil => exact h.ne rfl
      | cons _ _ => simp at hl
  simp [hamiltonianPathBetweenTwoPointsDec, bitDecode_bitEncode, hw, hf]

/-- The end `v` is a raw natural number; `v = 3` on three vertices is out of range, so the
instance is malformed. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2)], 0, 3) : HamiltonianPathBetweenTwoPointsInstance) :=
  fun h => absurd h.2.2 (by decide)

/-- The start `u` must also be below `n`. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2)], 5, 2) : HamiltonianPathBetweenTwoPointsInstance) :=
  fun h => absurd h.2.1 (by decide)

/-- A repeated edge keeps the Hamiltonian walk `0, 1`, but the edge list must be simple. -/
example : HamiltonianPathBetweenTwoPointsFeasible
      ((2, [(0, 1), (0, 1)], 0, 1) : HamiltonianPathBetweenTwoPointsInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (0, 1)], 0, 1) : HamiltonianPathBetweenTwoPointsInstance) :=
  ⟨⟨by decide, by decide, .cons (u := 0) (v := 1) (by decide) .nil,
      by unfold SimpleGraph.Walk.IsHamiltonian; decide⟩,
    fun h => absurd h.1 (by unfold HamiltonianPathUndirected.WellFormed; decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianPathBetweenTwoPointsDec [true] = false := by
  have h : bitDecode (α := HamiltonianPathBetweenTwoPointsInstance) [true] = none := rfl
  simp [hamiltonianPathBetweenTwoPointsDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPoints
