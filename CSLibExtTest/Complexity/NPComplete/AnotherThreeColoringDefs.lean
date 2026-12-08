/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AnotherThreeColoringDefs
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.AnotherThreeColoring

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : AnotherThreeColoringInstance) :
    anotherThreeColoringDec (bitEncode i) = true ↔
      WellFormed i ∧ AnotherThreeColoringFeasible i := by
  simp [anotherThreeColoringDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`, with the given coloring `c`. -/
private abbrev edge (c : List ℕ) : AnotherThreeColoringInstance := (2, [(0, 1)], c)

/-- Two vertices without an edge, both given color `0`. -/
private abbrev twoSame : AnotherThreeColoringInstance := (2, [], [0, 0])

/-- The two vertices of `edge c` are adjacent. -/
private theorem edge_adj (c : List ℕ) : (Graph (edge c)).Adj 0 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Two distinct colors are the images of `0` and `1` under some permutation of the colors. -/
private theorem perm_of_ne (a b : Fin 3) (h : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = a ∧ σ 1 = b := by
  have key : ∀ a b : Fin 3, a ≠ b →
      ∃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))), σ 0 = a ∧ σ 1 = b := by
    decide
  obtain ⟨σ, -, hσ⟩ := key a b h
  exact ⟨σ, hσ⟩

/-- Coloring the two isolated vertices `0` and `1` differently is another coloring: no
permutation sends their common given color to two different colors. -/
private theorem twoSame_feasible : AnotherThreeColoringFeasible twoSame := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => Fin.castLE (by decide) v) fun h => ?_, ?_⟩
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h
  · rintro ⟨σ, h⟩
    have h0 := h 0
    have h1 := h 1
    have hg : «given» twoSame 0 = «given» twoSame 1 := rfl
    rw [hg] at h0
    exact absurd (h0.trans h1.symm) (by decide)

/-- Every proper coloring of the edge gives its ends two different colors, which some
permutation of the colors makes the given ones; so there is no other coloring. -/
private theorem edge_infeasible : ¬ AnotherThreeColoringFeasible (edge [0, 1]) := by
  rintro ⟨f, hf⟩
  obtain ⟨σ, h0, h1⟩ := perm_of_ne (f 0) (f 1) (f.valid (edge_adj _))
  refine hf ⟨σ, fun v => ?_⟩
  fin_cases v
  · exact h0.symm
  · exact h1.symm

/-- The given coloring `[0, 1]` of the edge is proper, so the instance is well formed. -/
private theorem edge_wellFormed : WellFormed (edge [0, 1]) := by
  refine ⟨by decide, by decide, by decide, fun u v h => ?_⟩
  fin_cases u <;> fin_cases v <;>
    first
    | decide
    | exact absurd h (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])

/-- The decision problem accepts the encoding of `twoSame`. -/
example : anotherThreeColoringDec (bitEncode twoSame) = true := by
  have hw : WellFormed twoSame := by
    refine ⟨by decide, by decide, by decide, fun u v h => ?_⟩
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h
  simp [anotherThreeColoringDec, bitDecode_bitEncode, hw, twoSame_feasible]

/-- It rejects the encoding of the well-formed instance `edge [0, 1]`. -/
example : WellFormed (edge [0, 1]) ∧ anotherThreeColoringDec (bitEncode (edge [0, 1])) = false :=
  ⟨edge_wellFormed, by simp [anotherThreeColoringDec, bitDecode_bitEncode, edge_infeasible]⟩

/-- Colors are read modulo `3` by `given`: a listed `4` reads as `1`. -/
example : «given» (edge [0, 4]) 1 = 1 := by decide

/-- Malformed: the given coloring `[0, 0]` is not proper. No proper coloring is a permutation of
it, so the feasibility predicate alone accepts the instance; `WellFormed` rejects it. -/
example : AnotherThreeColoringFeasible (edge [0, 0]) ∧
    anotherThreeColoringDec (bitEncode (edge [0, 0])) = false := by
  have hw : ¬ WellFormed (edge [0, 0]) := fun h => h.2.2.2 0 1 (edge_adj _) rfl
  have hdec : anotherThreeColoringDec (bitEncode (edge [0, 0])) = false := by
    simp [anotherThreeColoringDec, bitDecode_bitEncode, hw]
  refine ⟨⟨SimpleGraph.Coloring.mk (fun v => Fin.castLE (by decide) v) ?_, ?_⟩, hdec⟩
  · intro u v h huv
    exact h.ne (Fin.castLE_injective _ huv)
  · rintro ⟨σ, h⟩
    have h0 := h 0
    have h1 := h 1
    have hg : «given» (edge [0, 0]) 0 = «given» (edge [0, 0]) 1 := rfl
    rw [hg] at h0
    exact absurd (h0.trans h1.symm) (by decide)

/-- Malformed: a color `3`, and a coloring list of the wrong length. -/
example : ¬ WellFormed (edge [0, 3]) ∧ ¬ WellFormed (edge [0]) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.2.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : anotherThreeColoringDec [true] = false := by
  have h : bitDecode (α := AnotherThreeColoringInstance) [true] = none := rfl
  simp [anotherThreeColoringDec, h]

end MetaMathlibExt.Complexity.NPComplete.AnotherThreeColoring
