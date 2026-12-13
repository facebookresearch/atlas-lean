/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesClawFreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesClawFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoCliquesInstance) :
    partitionIntoCliquesClawFreeDec (bitEncode i) = true ↔
      WellFormed i ∧ PartitionIntoCliquesFeasible i := by
  simp [partitionIntoCliquesClawFreeDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : PartitionIntoCliquesInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A graph whose distinct vertices are all adjacent is a single clique. -/
private theorem feasible_one (i : PartitionIntoCliquesInstance)
    (h : ∀ u v : Fin i.1, u ≠ v → (Graph i).Adj u v) (hK : 1 ≤ i.2.2) :
    PartitionIntoCliquesFeasible i :=
  ⟨1, hK, fun _ => 0, fun _ x _ y _ hxy => h x y hxy⟩

/-- With at most one clique, two distinct non-adjacent vertices cannot both be covered. -/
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

/-- The claw with centre `0` and leaves `1, 2, 3`, with bound `K`. -/
private abbrev claw (K : ℕ) : PartitionIntoCliquesInstance := (4, [(0, 1), (0, 2), (0, 3)], K)

/-- The claw is covered by the cliques `{0, 1}`, `{2}` and `{3}`. -/
private theorem claw_feasible : PartitionIntoCliquesFeasible (claw 3) := by
  refine ⟨3, le_rfl, fun v => if (v : ℕ) = 0 then 0 else ⟨(v : ℕ) - 1,
      by have h : (v : ℕ) < 4 := v.isLt; omega⟩,
    fun j x hx y hy hxy => ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy
  rw [graph_adj]
  fin_cases x <;> fin_cases y <;> fin_cases j <;> simp_all

/-- In the triangle any two distinct vertices are adjacent, so it has no claw. -/
private theorem tri_clawFree (K : ℕ) : (Graph (tri K)).IsClawFree :=
  fun ⟨_, l₁, l₂, _, _, _, _, h12, _, _, _, _, _, hn, _, _⟩ => hn (tri_adj K l₁ l₂ h12)

/-- The triangle is claw-free and one clique: the decision problem accepts the bound `1`. -/
example : partitionIntoCliquesClawFreeDec (bitEncode (tri 1)) = true := by
  have hw : WellFormed (tri 1) :=
    ⟨by unfold PartitionIntoCliques.WellFormed; decide, tri_clawFree 1⟩
  simp [partitionIntoCliquesClawFreeDec, bitDecode_bitEncode, hw,
    feasible_one (tri 1) (tri_adj 1) le_rfl]

set_option synthInstance.maxSize 512 in
/-- The path has only three vertices, so it has no claw, but its ends are not adjacent: the
well-formed bound `1` is rejected. -/
example : WellFormed (p3 1) ∧ partitionIntoCliquesClawFreeDec (bitEncode (p3 1)) = false := by
  have hcf : (Graph (p3 1)).IsClawFree := by
    rintro ⟨c, l₁, l₂, l₃, h1, h2, h3, h12, h13, h23, -⟩
    revert h1 h2 h3 h12 h13 h23
    revert c l₁ l₂ l₃
    show ∀ c l₁ l₂ l₃ : Fin 3, _
    decide
  exact ⟨⟨by unfold PartitionIntoCliques.WellFormed; decide, hcf⟩,
    by simp [partitionIntoCliquesClawFreeDec, bitDecode_bitEncode, p3_not_feasible]⟩

/-- The claw is covered by three cliques, but it is a claw: the decision problem rejects it. -/
example : PartitionIntoCliquesFeasible (claw 3) ∧
    partitionIntoCliquesClawFreeDec (bitEncode (claw 3)) = false := by
  have h : ¬ WellFormed (claw 3) := fun h => h.2 ⟨0, 1, 2, 3, by decide, by decide, by decide,
    by decide, by decide, by decide, by rw [graph_adj]; decide, by rw [graph_adj]; decide,
    by rw [graph_adj]; decide, by rw [graph_adj]; decide, by rw [graph_adj]; decide,
    by rw [graph_adj]; decide⟩
  exact ⟨claw_feasible, by simp [partitionIntoCliquesClawFreeDec, bitDecode_bitEncode, h]⟩

/-- The bound may not exceed the number of vertices. -/
example : ¬ PartitionIntoCliques.WellFormed (tri 4) := fun h => absurd h.2.2 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoCliquesClawFreeDec [true] = false := by
  have h : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [partitionIntoCliquesClawFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesClawFree
