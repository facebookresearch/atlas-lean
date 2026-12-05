/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesDuallyChordalDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesDuallyChordal

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques
  (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open MetaMathlibExt.Complexity.NPComplete.IndependentSetDuallyChordal
  (DuallyChordal IsMaximumNeighbourhoodOrdering)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoCliquesInstance) :
    partitionIntoCliquesDuallyChordalDec (bitEncode i) = true ↔
      WellFormed i ∧ PartitionIntoCliquesFeasible i := by
  simp [partitionIntoCliquesDuallyChordalDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : PartitionIntoCliquesInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A graph whose distinct vertices are all adjacent is a single clique. -/
private theorem feasible_one (i : PartitionIntoCliquesInstance)
    (h : ∀ u v : Fin i.1, u ≠ v → (Graph i).Adj u v) (hK : 1 ≤ i.2.2) :
    PartitionIntoCliquesFeasible i :=
  ⟨1, hK, fun _ => 0, fun _ x _ y _ hxy => h x y hxy⟩

/-- With at most one clique, two distinct non-adjacent vertices cannot both be covered: they
would share the only class. -/
private theorem not_feasible_one (i : PartitionIntoCliquesInstance) (hK : i.2.2 ≤ 1)
    (u v : Fin i.1) (huv : u ≠ v) (hn : ¬ (Graph i).Adj u v) :
    ¬ PartitionIntoCliquesFeasible i := by
  rintro ⟨k, hk, c, hc⟩
  have e : c v = c u := Fin.ext (by have := (c u).isLt; have := (c v).isLt; omega)
  exact hn (hc (c u) (show c u = c u from rfl) (show c v = c u from e) huv)

/-- The triangle `0 - 1 - 2 - 0` with bound `K`. -/
private abbrev tri (K : ℕ) : PartitionIntoCliquesInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- Distinct vertices of the triangle are adjacent. -/
private theorem tri_adj (K : ℕ) (u v : Fin 3) (h : u ≠ v) : (Graph (tri K)).Adj u v := by
  rw [graph_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- The path `0 - 1 - 2` with bound `K`. -/
private abbrev p3 (K : ℕ) : PartitionIntoCliquesInstance := (3, [(0, 1), (1, 2)], K)

/-- The ends of the path are not adjacent, so one clique does not cover it. -/
private theorem p3_not_feasible : ¬ PartitionIntoCliquesFeasible (p3 1) :=
  not_feasible_one _ le_rfl 0 2 (by decide) (by rw [graph_adj]; decide)

/-- The triangle is dually chordal: in the order `0, 1, 2` every vertex is its own maximum
neighbour, since the remaining vertices form a clique. -/
private theorem triangle_duallyChordal :
    DuallyChordal (Graph ((3, [(0, 1), (1, 2), (0, 2)], 3) : PartitionIntoCliquesInstance)) := by
  have hadj : ∀ u v : Fin 3,
      (Graph ((3, [(0, 1), (1, 2), (0, 2)], 3) : PartitionIntoCliquesInstance)).Adj u v ↔ u ≠ v :=
    fun u v => by
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      fin_cases u <;> fin_cases v <;> decide
  refine ⟨Equiv.refl _, ?_⟩
  unfold IsMaximumNeighbourhoodOrdering
  simp only [Equiv.refl_apply, hadj]
  decide

/-- The path `0 - 1 - 2` is dually chordal: in the order `0, 1, 2`, vertex `1` is a maximum
neighbour of `0` and of itself. -/
private theorem path_duallyChordal :
    DuallyChordal (Graph ((3, [(0, 1), (1, 2)], 3) : PartitionIntoCliquesInstance)) := by
  have hadj : ∀ u v : Fin 3,
      (Graph ((3, [(0, 1), (1, 2)], 3) : PartitionIntoCliquesInstance)).Adj u v ↔
        (u : ℕ) + 1 = v ∨ (v : ℕ) + 1 = u :=
    fun u v => by
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      fin_cases u <;> fin_cases v <;> decide
  refine ⟨Equiv.refl _, ?_⟩
  unfold IsMaximumNeighbourhoodOrdering
  simp only [Equiv.refl_apply, hadj]
  decide

/-- The 4-cycle `0 - 1 - 2 - 3 - 0` is not dually chordal: whichever vertex comes first, the
closed neighbourhoods of its two neighbours together cover all four vertices, and no closed
neighbourhood does. -/
private theorem c4_not_duallyChordal :
    ¬ DuallyChordal
      (Graph ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2) : PartitionIntoCliquesInstance)) := by
  rintro ⟨σ, h⟩
  set G := Graph ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2) : PartitionIntoCliquesInstance)
  have hadj : ∀ u v : Fin 4, G.Adj u v ↔ ((u : ℕ) + 1) % 4 = v ∨ ((v : ℕ) + 1) % 4 = u :=
    fun u v => by
      simp only [G, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      fin_cases u <;> fin_cases v <;> decide
  obtain ⟨j, -, hj, hk⟩ := h 0
  have key : ∀ w x : Fin 4, (w = σ 0 ∨ G.Adj (σ 0) w) → (x = w ∨ G.Adj w x) →
      (x = σ j ∨ G.Adj (σ j) x) := by
    intro w x hw hx
    have := hk (σ.symm w) (Fin.zero_le _)
      (by rcases hw with rfl | hw
          · exact Or.inl (by simp)
          · exact Or.inr (by simpa using hw))
      (σ.symm x) (Fin.zero_le _)
      (by rcases hx with rfl | hx
          · exact Or.inl rfl
          · exact Or.inr (by simpa using hx))
    rcases this with h | h
    · exact Or.inl (by rw [← h, Equiv.apply_symm_apply])
    · exact Or.inr (by simpa using h)
  have hj' : σ j = σ 0 ∨ G.Adj (σ 0) (σ j) := by
    rcases hj with rfl | hj
    · exact Or.inl rfl
    · exact Or.inr hj
  have closed : ∀ v u : Fin 4, (u = v ∨ (((v : ℕ) + 1) % 4 = u ∨ ((u : ℕ) + 1) % 4 = v)) →
      (∀ w x : Fin 4, (w = v ∨ (((v : ℕ) + 1) % 4 = w ∨ ((w : ℕ) + 1) % 4 = v)) →
        (x = w ∨ (((w : ℕ) + 1) % 4 = x ∨ ((x : ℕ) + 1) % 4 = w)) →
        (x = u ∨ (((u : ℕ) + 1) % 4 = x ∨ ((x : ℕ) + 1) % 4 = u))) → False := by
    decide
  refine closed (σ 0) (σ j) (by simpa only [hadj] using hj') fun w x hw hx => ?_
  have := key w x (by simpa only [hadj] using hw) (by simpa only [hadj] using hx)
  simpa only [hadj] using this

/-- The triangle is dually chordal and one clique: the decision problem accepts the bound `1`. -/
example : partitionIntoCliquesDuallyChordalDec (bitEncode (tri 1)) = true := by
  have hw : WellFormed (tri 1) :=
    ⟨by unfold PartitionIntoCliques.WellFormed; decide, triangle_duallyChordal⟩
  simp [partitionIntoCliquesDuallyChordalDec, bitDecode_bitEncode, hw,
      feasible_one (tri 1) (tri_adj 1) le_rfl]

/-- The path is dually chordal, but its ends are not adjacent: the well-formed bound `1` is
rejected. -/
example : WellFormed (p3 1) ∧ partitionIntoCliquesDuallyChordalDec (bitEncode (p3 1)) = false :=
  ⟨⟨by unfold PartitionIntoCliques.WellFormed; decide, path_duallyChordal⟩,
    by simp [partitionIntoCliquesDuallyChordalDec, bitDecode_bitEncode, p3_not_feasible]⟩

/-- The 4-cycle is covered by the cliques `{0, 1}` and `{2, 3}`, but it is not dually chordal:
the decision problem rejects the bound `2`. -/
example : PartitionIntoCliquesFeasible ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2) :
      PartitionIntoCliquesInstance) ∧
    partitionIntoCliquesDuallyChordalDec (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2) :
      PartitionIntoCliquesInstance)) = false := by
  have h : ¬ WellFormed ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2) : PartitionIntoCliquesInstance) :=
    fun h => c4_not_duallyChordal h.2
  refine ⟨⟨2, le_rfl, fun v => if (v : ℕ) < 2 then 0 else 1, fun j x hx y hy hxy => ?_⟩,
    by simp [partitionIntoCliquesDuallyChordalDec, bitDecode_bitEncode, h]⟩
  simp only [Set.mem_ofPred_eq] at hx hy
  rw [graph_adj]
  fin_cases x <;> fin_cases y <;> fin_cases j <;> simp_all

/-- The bound may not exceed the number of vertices, although two cliques cover the edge. -/
example : PartitionIntoCliquesFeasible ((2, [(0, 1)], 3) : PartitionIntoCliquesInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 3) : PartitionIntoCliquesInstance) :=
  ⟨feasible_one _ (fun u v huv => by rw [graph_adj]; fin_cases u <;> fin_cases v <;> simp_all)
    (by decide), fun h => absurd h.1.2.2 (by decide)⟩

/-- The bound must be positive. -/
example : ¬ WellFormed ((2, [(0, 1)], 0) : PartitionIntoCliquesInstance) := fun h =>
  absurd h.1.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoCliquesDuallyChordalDec [true] = false := by
  have h : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [partitionIntoCliquesDuallyChordalDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesDuallyChordal
