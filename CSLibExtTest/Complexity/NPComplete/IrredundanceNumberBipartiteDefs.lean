/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IrredundanceNumberBipartiteDefs

namespace MetaMathlibExt.Complexity.NPComplete.IrredundanceNumberBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : GraphColoringInstance) :
    irredundanceNumberBipartiteDec (bitEncode i) = true ↔ WellFormed i ∧ IrredundanceNumberBipartiteFeasible i := by
  simp [irredundanceNumberBipartiteDec, bitDecode_bitEncode]

/-- A graph on `Fin n` is bipartite when the parity of its vertices is a proper coloring. -/
private theorem isBipartite_of_parity {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ u v, G.Adj u v → (u : ℕ) % 2 ≠ (v : ℕ) % 2) : G.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v => (⟨(v : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
    (fun {u v} huv heq => h u v huv (congrArg Fin.val heq))⟩

/-- Without edges no vertex is redundant, so every set is irredundant. -/
private theorem irredundant_nil (n K : ℕ) (S : Finset (Fin n)) :
    IsIrredundant (Graph ((n, [], K) : GraphColoringInstance)) S :=
  fun v _ ⟨⟨_, _, _, h⟩, _⟩ => by simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- Without edges the only maximal irredundant set is the whole vertex set. -/
private theorem maximal_nil {n K : ℕ} {S : Finset (Fin n)}
    (h : Maximal (IsIrredundant (Graph ((n, [], K) : GraphColoringInstance))) S) :
    S = Finset.univ :=
  Finset.eq_univ_of_forall fun v => h.2 (irredundant_nil n K _) (Finset.subset_univ S)
    (Finset.mem_univ v)

/-- A graph without edges is well formed and bipartite. -/
private theorem wellFormed_nil (n K : ℕ) (h0 : 0 < K) (hK : K ≤ n) :
    WellFormed ((n, [], K) : GraphColoringInstance) :=
  ⟨by unfold GraphColoring.WellFormed; simp, isBipartite_of_parity fun u v h => by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h, h0, hK⟩

/-- One vertex is a maximal irredundant set of size one. -/
private theorem one_feasible :
    IrredundanceNumberBipartiteFeasible ((1, [], 1) : GraphColoringInstance) :=
  ⟨Finset.univ, ⟨irredundant_nil 1 1 _, fun _ _ _ => Finset.subset_univ _⟩, by simp⟩

/-- Two isolated vertices have irredundance number two. -/
private theorem two_not_feasible :
    ¬ IrredundanceNumberBipartiteFeasible ((2, [], 1) : GraphColoringInstance) := by
  rintro ⟨S, hS, hc⟩
  rw [maximal_nil hS] at hc
  simp at hc

/-- The decision problem accepts the encoding of one vertex with bound `1`. -/
example : irredundanceNumberBipartiteDec (bitEncode ((1, [], 1) : GraphColoringInstance)) = true :=
  (dec_bitEncode _).2 ⟨wellFormed_nil 1 1 (by decide) le_rfl, one_feasible⟩

/-- It rejects two isolated vertices with bound `1`, a well-formed instance of irredundance
number two. -/
example : WellFormed ((2, [], 1) : GraphColoringInstance) ∧
    irredundanceNumberBipartiteDec (bitEncode ((2, [], 1) : GraphColoringInstance)) = false :=
  ⟨wellFormed_nil 2 1 (by decide) (by decide), by
    simp [irredundanceNumberBipartiteDec, bitDecode_bitEncode, two_not_feasible]⟩

/-- It rejects a malformed feasible instance: with no vertex and bound `0` the empty set is a
maximal irredundant set of size `0`, and only the requirement `0 < K` rejects it. -/
example : IrredundanceNumberBipartiteFeasible ((0, [], 0) : GraphColoringInstance) ∧
    irredundanceNumberBipartiteDec (bitEncode ((0, [], 0) : GraphColoringInstance)) = false := by
  have hw : ¬ WellFormed ((0, [], 0) : GraphColoringInstance) := fun h => absurd h.2.2.1 (by decide)
  refine ⟨⟨∅, ⟨irredundant_nil 0 0 _, fun T _ _ => ?_⟩, by simp⟩, ?_⟩
  · intro v
    exact v.elim0
  · simp [irredundanceNumberBipartiteDec, bitDecode_bitEncode, hw]

/-- The triangle on `0, 1, 2`, with bound `1`. -/
private abbrev triangle : GraphColoringInstance := (3, [(0, 1), (1, 2), (2, 0)], 1)

/-- Malformed: the triangle is not bipartite. -/
example : ¬ WellFormed triangle := by
  rintro ⟨-, ⟨c⟩, -⟩
  have h01 := c.valid (show (Graph triangle).Adj 0 1 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have h12 := c.valid (show (Graph triangle).Adj 1 2 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have h02 := c.valid (show (Graph triangle).Adj 0 2 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  generalize c 0 = a at h01 h02
  generalize c 1 = b at h01 h12
  generalize c 2 = d at h12 h02
  revert a b d
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : irredundanceNumberBipartiteDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [irredundanceNumberBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.IrredundanceNumberBipartite
