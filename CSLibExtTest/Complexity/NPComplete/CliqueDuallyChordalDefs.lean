/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CliqueDuallyChordalDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CliqueDuallyChordal

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open CliqueClawFree (CliqueClawFreeInstance Graph CliqueClawFreeFeasible)
open IndependentSetDuallyChordal (DuallyChordal IsMaximumNeighbourhoodOrdering)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CliqueClawFreeInstance) :
    cliqueDuallyChordalDec (bitEncode i) = true ↔ WellFormed i ∧ CliqueClawFreeFeasible i := by
  simp [cliqueDuallyChordalDec, bitDecode_bitEncode]

/-- The triangle is dually chordal: in the order `0, 1, 2` every vertex is its own maximum
neighbour, since the remaining vertices form a clique. -/
private theorem triangle_duallyChordal :
    DuallyChordal (Graph ((3, [(0, 1), (1, 2), (0, 2)], 3) : CliqueClawFreeInstance)) := by
  have hadj : ∀ u v : Fin 3,
      (Graph ((3, [(0, 1), (1, 2), (0, 2)], 3) : CliqueClawFreeInstance)).Adj u v ↔ u ≠ v :=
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
    DuallyChordal (Graph ((3, [(0, 1), (1, 2)], 3) : CliqueClawFreeInstance)) := by
  have hadj : ∀ u v : Fin 3,
      (Graph ((3, [(0, 1), (1, 2)], 3) : CliqueClawFreeInstance)).Adj u v ↔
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
      (Graph ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2) : CliqueClawFreeInstance)) := by
  rintro ⟨σ, h⟩
  set G := Graph ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2) : CliqueClawFreeInstance)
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

/-- The triangle is a dually chordal clique of size three: accepted with `K = 3`. -/
example : cliqueDuallyChordalDec
    (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 3) : CliqueClawFreeInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 3) : CliqueClawFreeInstance) :=
    ⟨by decide, triangle_duallyChordal, by decide, le_rfl⟩
  have hf : CliqueClawFreeFeasible ((3, [(0, 1), (1, 2), (0, 2)], 3) : CliqueClawFreeInstance) :=
    ⟨Finset.univ, by simp, fun x _ y _ hxy => by
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      fin_cases x <;> fin_cases y <;> simp_all⟩
  simp [cliqueDuallyChordalDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 - 1 - 2` is dually chordal but has no clique of size three: rejected with
`K = 3`. -/
example : cliqueDuallyChordalDec
    (bitEncode ((3, [(0, 1), (1, 2)], 3) : CliqueClawFreeInstance)) = false := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 3) : CliqueClawFreeInstance) :=
    ⟨by decide, path_duallyChordal, by decide, le_rfl⟩
  have hf : ¬ CliqueClawFreeFeasible ((3, [(0, 1), (1, 2)], 3) : CliqueClawFreeInstance) := by
    rintro ⟨S, hS, hc⟩
    have h3 : S.card ≤ 3 := by simpa using S.card_le_univ
    dsimp only at hS
    have hu : S = Finset.univ := Finset.eq_univ_of_card _ (by simp; omega)
    subst hu
    have h := hc (Finset.mem_coe.2 (Finset.mem_univ (0 : Fin 3)))
      (Finset.mem_coe.2 (Finset.mem_univ 2)) (by decide)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
  simp [cliqueDuallyChordalDec, bitDecode_bitEncode, hw, hf]

/-- The 4-cycle has the clique `{0, 1}` of size two, but it is not dually chordal: the
dually-chordal clause rejects it. -/
example : CliqueClawFreeFeasible
      ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2) : CliqueClawFreeInstance) ∧
    cliqueDuallyChordalDec (bitEncode
      ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2) : CliqueClawFreeInstance)) = false := by
  have hw : ¬ WellFormed ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2) : CliqueClawFreeInstance) :=
    fun h => c4_not_duallyChordal h.2.1
  refine ⟨⟨{0, 1}, by decide, ?_⟩, by simp [cliqueDuallyChordalDec, bitDecode_bitEncode, hw]⟩
  rw [Finset.coe_pair, SimpleGraph.isClique_pair]
  intro
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

/-- The bound `0` is met by the empty clique, but the instance must have `0 < K`. -/
example : CliqueClawFreeFeasible ((2, [(0, 1)], 0) : CliqueClawFreeInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 0) : CliqueClawFreeInstance) :=
  ⟨⟨∅, le_rfl, by simp⟩, fun h => absurd h.2.2.1 (by decide)⟩

/-- A bound above the number of vertices is malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], 3) : CliqueClawFreeInstance) := fun h =>
  absurd h.2.2.2 (by decide)

/-- A repeated edge is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)], 1) : CliqueClawFreeInstance) := fun h =>
  absurd h.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cliqueDuallyChordalDec [true] = false := by
  have h : bitDecode (α := CliqueClawFreeInstance) [true] = none := rfl
  simp [cliqueDuallyChordalDec, h]

end MetaMathlibExt.Complexity.NPComplete.CliqueDuallyChordal
