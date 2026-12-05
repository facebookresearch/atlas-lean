/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CycleRankDefs

namespace MetaMathlibExt.Complexity.NPComplete.CycleRank

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CycleRankInstance) :
    cycleRankDec (bitEncode i) = true ↔ WellFormed i ∧ CycleRankFeasible i := by
  simp [cycleRankDec, bitDecode_bitEncode]

/-- The two-cycle `0 → 1 → 0` with rank bound `K`. -/
private abbrev twoCycle (K : ℕ) : CycleRankInstance := (2, [(0, 1), (1, 0)], K)

/-- The single arc `0 → 1` with rank bound `K`. -/
private abbrev arc (K : ℕ) : CycleRankInstance := (2, [(0, 1)], K)

/-- One vertex with a loop, and rank bound `K`. -/
private abbrev loop (K : ℕ) : CycleRankInstance := (1, [(0, 0)], K)

/-- A vertex lies in its own strongly connected component. -/
private theorem self_mem_component {n : ℕ} (G : Digraph (Fin n)) {S : Finset (Fin n)}
    {v : Fin n} (hv : v ∈ S) : v ∈ component G S v := by
  classical
  unfold component
  exact Finset.mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- The two vertices of the two-cycle form one strongly connected component with an arc. -/
private theorem twoCycle_nontrivial (K : ℕ) :
    IsNontrivial (Graph (twoCycle K)) (component (Graph (twoCycle K)) Finset.univ 0) := by
  classical
  have h01 : (Graph (twoCycle K)).Adj 0 1 := by simp [Graph]
  have h10 : (Graph (twoCycle K)).Adj 1 0 := by simp [Graph]
  refine ⟨0, self_mem_component _ (Finset.mem_univ _), 1, ?_, h01⟩
  unfold component
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, h01⟩,
    Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, h10⟩⟩

/-- Removing one vertex of the two-cycle leaves rank `0`, so its cycle rank is at most `1`. -/
private theorem twoCycle1_feasible : CycleRankFeasible (twoCycle 1) := by
  classical
  intro v hv _
  refine ⟨v, self_mem_component _ hv, fun w _ => ?_⟩
  rintro ⟨a, ha, b, hb, hab⟩
  have sub : ∀ x ∈ component (Graph (twoCycle 1)) ((component (Graph (twoCycle 1))
      Finset.univ v).erase v) w, x ≠ v := fun x hx => by
    unfold component at hx
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
  have two : ∀ x y z : Fin 2, x ≠ z → y ≠ z → x = y := by decide
  have e : a = b := two a b v (sub a ha) (sub b hb)
  subst e
  have noLoop : ∀ x : Fin 2, ((x : ℕ), (x : ℕ)) ∉ [(0, 1), (1, 0)] := by decide
  exact noLoop a hab

/-- The decision problem accepts the two-cycle with rank bound `1`. -/
example : cycleRankDec (bitEncode (twoCycle 1)) = true := by
  have hw : WellFormed (twoCycle 1) := by unfold WellFormed; decide
  simp [cycleRankDec, bitDecode_bitEncode, hw, twoCycle1_feasible]

/-- A cycle has rank at least `1`. -/
private theorem twoCycle0_infeasible : ¬ CycleRankFeasible (twoCycle 0) :=
  fun h => h 0 (Finset.mem_univ _) (twoCycle_nontrivial 0)

/-- The decision problem rejects the well-formed two-cycle with rank bound `0`. -/
example : WellFormed (twoCycle 0) ∧ cycleRankDec (bitEncode (twoCycle 0)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [cycleRankDec, bitDecode_bitEncode, twoCycle0_infeasible]

/-- Along arcs of `0 → 1` the vertex index never decreases. -/
private theorem arc_reach_le {S : Finset (Fin 2)} {u v : Fin 2}
    (h : ReachIn (Graph (arc 0)) S u v) : (u : ℕ) ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    obtain ⟨-, -, hadj⟩ := hbc
    have step : ∀ a b : Fin 2, ((a : ℕ), (b : ℕ)) ∈ [(0, 1)] → (a : ℕ) ≤ b := by decide
    exact ih.trans (step _ _ hadj)

/-- An acyclic digraph has rank `0`: every strongly connected component is a single vertex. -/
private theorem arc0_feasible : CycleRankFeasible (arc 0) := by
  classical
  intro v _
  rintro ⟨a, ha, b, hb, hab⟩
  have single : ∀ x ∈ component (Graph (arc 0)) Finset.univ v, x = v := fun x hx => by
    unfold component at hx
    obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.mp hx
    exact Fin.ext (le_antisymm (arc_reach_le h₂) (arc_reach_le h₁))
  rw [single a ha, single b hb] at hab
  have noLoop : ∀ x : Fin 2, ((x : ℕ), (x : ℕ)) ∉ [(0, 1)] := by decide
  exact noLoop v hab

/-- The decision problem accepts the single arc with rank bound `0`. -/
example : cycleRankDec (bitEncode (arc 0)) = true := by
  have hw : WellFormed (arc 0) := by unfold WellFormed; decide
  simp [cycleRankDec, bitDecode_bitEncode, hw, arc0_feasible]

/-- Loops are allowed, and a loop is a cycle: rank `0` fails. -/
example : WellFormed (loop 0) ∧ ¬ CycleRankFeasible (loop 0) := by
  classical
  refine ⟨by unfold WellFormed; decide, fun h => h 0 (Finset.mem_univ _) ?_⟩
  exact ⟨0, self_mem_component _ (Finset.mem_univ _), 0, self_mem_component _ (Finset.mem_univ _),
    by simp [Graph]⟩

/-- Deleting the looped vertex leaves nothing, so the loop has rank `1`. -/
example : CycleRankFeasible (loop 1) := by
  classical
  intro v hv _
  refine ⟨v, self_mem_component _ hv, fun w hw => ?_⟩
  have hsub := (Finset.mem_erase.mp hw)
  exact absurd (Subsingleton.elim w v) hsub.1

/-- Repeated arcs are malformed, though the digraph is acyclic. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)], 0) : CycleRankInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cycleRankDec [true] = false := by
  have h : bitDecode (α := CycleRankInstance) [true] = none := rfl
  simp [cycleRankDec, h]

end MetaMathlibExt.Complexity.NPComplete.CycleRank
