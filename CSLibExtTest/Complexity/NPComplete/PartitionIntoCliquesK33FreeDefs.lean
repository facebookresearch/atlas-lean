/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK33FreeDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK33Free

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques
  (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free (HasK33Subdivision)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoCliquesInstance) :
    partitionIntoCliquesK33FreeDec (bitEncode i) = true ↔
      WellFormed i ∧ PartitionIntoCliquesFeasible i := by
  simp [partitionIntoCliquesK33FreeDec, bitDecode_bitEncode]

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

/-- A `K₃,₃` subdivision needs six distinct branch vertices. -/
private theorem not_hasK33Subdivision_of_card {n : ℕ} (hn : n < 6) (G : SimpleGraph (Fin n)) :
    ¬ HasK33Subdivision G := by
  rintro ⟨a, b, -, hinj, -, -⟩
  have := Fintype.card_le_of_injective _ hinj
  simp at this
  omega

/-- The complete bipartite graph `K₃,₃` with parts `{0, 1, 2}` and `{3, 4, 5}`, with bound `3`. -/
private abbrev k33 : PartitionIntoCliquesInstance :=
  (6, [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)], 3)

/-- `K₃,₃` itself contains a `K₃,₃` subdivision: its nine edges are the nine paths. -/
private theorem k33_hasK33Subdivision : HasK33Subdivision (Graph k33) := by
  have hadj : ∀ i j : Fin 3, (Graph k33).Adj (![0, 1, 2] i) (![3, 4, 5] j) := by
    intro i j
    rw [graph_adj]
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨![0, 1, 2], ![3, 4, 5], fun i j => (hadj i j).toWalk, by decide, fun i j => ?_,
    fun i j k l _ v hv _ => ?_⟩
  · simp [SimpleGraph.Walk.isPath_def, (hadj i j).ne]
  · simpa using hv

/-- The triangle has no `K₃,₃` subdivision and is one clique: the decision problem accepts the
bound `1`. -/
example : partitionIntoCliquesK33FreeDec (bitEncode (tri 1)) = true := by
  have hw : WellFormed (tri 1) :=
    ⟨by unfold PartitionIntoCliques.WellFormed; decide, not_hasK33Subdivision_of_card (by decide) _⟩
  simp [partitionIntoCliquesK33FreeDec, bitDecode_bitEncode, hw,
      feasible_one (tri 1) (tri_adj 1) le_rfl]

/-- The path has no `K₃,₃` subdivision, but its ends are not adjacent: the well-formed bound `1`
is rejected. -/
example : WellFormed (p3 1) ∧ partitionIntoCliquesK33FreeDec (bitEncode (p3 1)) = false :=
  ⟨⟨by unfold PartitionIntoCliques.WellFormed; decide, not_hasK33Subdivision_of_card (by decide) _⟩,
    by simp [partitionIntoCliquesK33FreeDec, bitDecode_bitEncode, p3_not_feasible]⟩

/-- `K₃,₃` is covered by the three cliques `{0, 3}`, `{1, 4}`, `{2, 5}`, but it contains a `K₃,₃`
subdivision: the decision problem rejects it. -/
example : PartitionIntoCliques.WellFormed k33 ∧ PartitionIntoCliquesFeasible k33 ∧
    partitionIntoCliquesK33FreeDec (bitEncode k33) = false := by
  have h : ¬ WellFormed k33 := fun h => h.2 k33_hasK33Subdivision
  refine ⟨by unfold PartitionIntoCliques.WellFormed; decide,
    ⟨3, le_rfl, fun v => ⟨(v : ℕ) % 3, Nat.mod_lt _ (by decide)⟩, fun j x hx y hy hxy => ?_⟩,
    by simp [partitionIntoCliquesK33FreeDec, bitDecode_bitEncode, h]⟩
  have e : (x : ℕ) % 3 = (y : ℕ) % 3 := congrArg Fin.val (hx.trans hy.symm)
  clear hx hy
  rw [graph_adj]
  revert e hxy
  revert x y
  decide

/-- The bound may not exceed the number of vertices, although two cliques cover the edge. -/
example : PartitionIntoCliquesFeasible ((2, [(0, 1)], 3) : PartitionIntoCliquesInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 3) : PartitionIntoCliquesInstance) :=
  ⟨feasible_one _ (fun u v huv => by rw [graph_adj]; fin_cases u <;> fin_cases v <;> simp_all)
    (by decide), fun h => absurd h.1.2.2 (by decide)⟩

/-- The bound must be positive. -/
example : ¬ WellFormed ((2, [(0, 1)], 0) : PartitionIntoCliquesInstance) := fun h =>
  absurd h.1.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoCliquesK33FreeDec [true] = false := by
  have h : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [partitionIntoCliquesK33FreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK33Free
