/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InducedPathBipartiteDefs

namespace MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.InducedPath (InducedPathInstance InducedPathFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : InducedPathInstance) :
    inducedPathBipartiteDec (bitEncode i) = true ↔ WellFormed i ∧ InducedPathFeasible i := by
  simp [inducedPathBipartiteDec, bitDecode_bitEncode]

/-- The path `0 - 1 - 2`, asking for an induced path on three vertices. -/
private abbrev path3 : InducedPathInstance := (3, [(0, 1), (1, 2)], 3)

/-- Three vertices and no edge, asking for an induced path on two vertices. -/
private abbrev empty3 : InducedPathInstance := (3, [], 2)

/-- The triangle, asking for an induced path on two vertices. -/
private abbrev triangle : InducedPathInstance := (3, [(0, 1), (1, 2), (2, 0)], 2)

/-- A graph on `Fin n` is bipartite when the parity of its vertices is a proper coloring. -/
private theorem isBipartite_of_parity {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ u v, G.Adj u v → (u : ℕ) % 2 ≠ (v : ℕ) % 2) : G.IsBipartite :=
  ⟨Coloring.mk (fun v => (⟨(v : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
    (fun {u v} huv heq => h u v huv (congrArg Fin.val heq))⟩

/-- The path is well formed: the parity coloring is proper. -/
private theorem path3_wellFormed : WellFormed path3 := by
  refine ⟨by unfold InducedPath.WellFormed; decide, isBipartite_of_parity ?_⟩
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Three vertices and no edge are well formed. -/
private theorem empty3_wellFormed : WellFormed empty3 :=
  ⟨by unfold InducedPath.WellFormed; decide, isBipartite_of_parity fun u v h => by
    simp [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩

/-- The path is feasible: the identity embeds the path on three vertices. -/
private theorem path3_feasible : InducedPathFeasible path3 :=
  ⟨3, le_rfl, ⟨{ toFun := id
                 inj' := fun _ _ h => h
                 map_rel_iff' := by
                   intro a b
                   fin_cases a <;> fin_cases b <;>
                     simp [pathGraph_adj, InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph] }⟩⟩

/-- Without edges there is no induced path on two vertices: its edge would map to an edge. -/
private theorem empty3_not_feasible : ¬ InducedPathFeasible empty3 := by
  rintro ⟨m, hm, ⟨f⟩⟩
  change 2 ≤ m at hm
  have h := f.map_rel_iff.2 (show (pathGraph m).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ by
    simp [pathGraph_adj])
  simp [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- The triangle has the induced path `0 - 1` on two vertices. -/
private theorem triangle_feasible : InducedPathFeasible triangle :=
  ⟨2, le_rfl, ⟨{ toFun := Fin.castLE (by decide)
                 inj' := Fin.castLE_injective _
                 map_rel_iff' := by
                   intro a b
                   fin_cases a <;> fin_cases b <;>
                     simp [pathGraph_adj, InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph] }⟩⟩

/-- The triangle is not bipartite: two colors cannot separate three pairwise adjacent
vertices. -/
private theorem triangle_not_bipartite : ¬ (InducedPath.Graph triangle).IsBipartite := by
  rintro ⟨c⟩
  have h01 := c.valid (show (InducedPath.Graph triangle).Adj 0 1 by
    simp [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph])
  have h12 := c.valid (show (InducedPath.Graph triangle).Adj 1 2 by
    simp [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph])
  have h02 := c.valid (show (InducedPath.Graph triangle).Adj 0 2 by
    simp [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph])
  generalize c 0 = a at h01 h02
  generalize c 1 = b at h01 h12
  generalize c 2 = d at h12 h02
  revert a b d
  decide

/-- The decision problem accepts the encoding of the path. -/
example : inducedPathBipartiteDec (bitEncode path3) = true := by
  simp [inducedPathBipartiteDec, bitDecode_bitEncode, path3_wellFormed, path3_feasible]

/-- It rejects the encoding of three vertices and no edge, a well-formed bipartite instance with
no induced path on two vertices. -/
example : WellFormed empty3 ∧ inducedPathBipartiteDec (bitEncode empty3) = false :=
  ⟨empty3_wellFormed, by simp [inducedPathBipartiteDec, bitDecode_bitEncode, empty3_not_feasible]⟩

/-- It rejects the triangle, which has an induced path on two vertices but is not bipartite: only
well formedness rejects it. -/
example : InducedPathFeasible triangle ∧ inducedPathBipartiteDec (bitEncode triangle) = false := by
  have hw : ¬ WellFormed triangle := fun h => triangle_not_bipartite h.2
  exact ⟨triangle_feasible, by simp [inducedPathBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the underlying INDUCED PATH instance asks for `K = 0`. -/
example : ¬ WellFormed ((3, [(0, 1)], 0) : InducedPathInstance) := fun h =>
  absurd h.1 (by unfold InducedPath.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : inducedPathBipartiteDec [true] = false := by
  have h : bitDecode (α := InducedPathInstance) [true] = none := rfl
  simp [inducedPathBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite
