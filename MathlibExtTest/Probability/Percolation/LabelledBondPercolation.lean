/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Percolation.LabelledBondPercolation

/-! Regression examples for a loop, two parallel bonds, and the right Cayley specialization. -/

open MathlibExt.Probability.LabelledBondPercolation
open ProbabilityTheory

namespace LabelledBondPercolationTest

-- Label 0 is a loop at `false`; labels 1 and 2 both join `false` and `true`.
private def graph : BondGraph Bool (Fin 3) :=
  ⟨fun e ↦ if e = 0 then s(false, false) else s(false, true)⟩

private lemma loop_ends : graph.ends 0 = s(false, false) := rfl
private lemma left_ends : graph.ends 1 = s(false, true) := rfl
private lemma right_ends : graph.ends 2 = s(false, true) := rfl

private def onlyLoop : Set (Fin 3) := {0}
private def onlyLeft : Set (Fin 3) := {1}
private def onlyRight : Set (Fin 3) := {2}

example : graph.incidentLabels false = Set.univ := by
  ext e
  change false ∈ graph.ends e ↔ e ∈ (Set.univ : Set (Fin 3))
  by_cases h : e = 0 <;> simp [graph, h, Sym2.mem_iff]

example : graph.OpenStep onlyLoop false false :=
  ⟨0, Set.mem_singleton _, loop_ends⟩

private lemma onlyLoop_graph : graph.openGraph onlyLoop = ⊥ := by
  apply le_antisymm _ bot_le
  rw [SimpleGraph.le_iff_adj]
  intro x y h
  obtain ⟨hne, e, he, hend⟩ := (graph.openGraph_adj onlyLoop x y).mp h
  have he0 : e = 0 := Set.mem_singleton_iff.mp he
  have hdiag : (s(x, y) : Sym2 Bool).IsDiag := by
    rw [← hend, he0, loop_ends, Sym2.mk_isDiag_iff]
  exact (hne (Sym2.mk_isDiag_iff.mp hdiag)).elim

example : false ∈ graph.cluster ∅ false := graph.self_mem_cluster ∅ false

example : graph.cluster onlyLoop false = {false} := by
  ext v
  change (graph.openGraph onlyLoop).Reachable false v ↔ v ∈ ({false} : Set Bool)
  rw [onlyLoop_graph, SimpleGraph.reachable_bot, Set.mem_singleton_iff]
  exact eq_comm

-- The parallel bonds give different configurations even though the connectivity graph agrees.
example : onlyLeft ≠ onlyRight := by
  intro h
  have hl : (1 : Fin 3) ∈ onlyLeft := Set.mem_singleton _
  have hr : (1 : Fin 3) ∈ onlyRight := h ▸ hl
  exact (by decide : (1 : Fin 3) ≠ 2) (Set.mem_singleton_iff.mp hr)

example : graph.openGraph onlyLeft = graph.openGraph onlyRight := by
  simp only [BondGraph.openGraph, onlyLeft, onlyRight, Set.image_singleton, left_ends, right_ends]

-- Under the native law, the left-only configuration retains one coordinate and closes the rest.
example (p : unitInterval) :
    (setBernoulli (Set.univ : Set (Fin 3)) p).real {onlyLeft} =
      (p : ℝ) * (1 - (p : ℝ)) ^ ((Set.univ : Set (Fin 3)) \ onlyLeft).ncard := by
  calc
    _ = (p : ℝ) ^ onlyLeft.ncard * (1 - (p : ℝ)) ^ ((Set.univ : Set (Fin 3)) \ onlyLeft).ncard :=
      setBernoulli_real_singleton p (Set.subset_univ _) Set.finite_univ
    _ = _ := by simp only [onlyLeft, Set.ncard_singleton, pow_one]

example : true ∈ graph.cluster onlyLeft false := by
  change (graph.openGraph onlyLeft).Reachable false true
  apply (graph.reachable_iff_openSteps onlyLeft false true).mpr
  exact Relation.ReflTransGen.single ⟨1, Set.mem_singleton _, left_ends⟩

example : graph.ambientDistance false true = 1 := by
  apply SimpleGraph.dist_eq_one_iff_adj.mpr
  exact (graph.openGraph_adj Set.univ false true).mpr
    ⟨by decide, 2, Set.mem_univ _, right_ends⟩

example : graph.intrinsicDistance onlyLoop false true = 0 := by
  rw [BondGraph.intrinsicDistance, onlyLoop_graph, SimpleGraph.dist_bot]

private def draws (e : Fin 3) : unitInterval := if e = 1 then 0 else 1

-- The convention is `≤`, so a draw of exactly zero is retained at `p = 0`.
example : retainedLabels draws 0 = onlyLeft := by
  ext e
  change draws e ≤ (0 : unitInterval) ↔ e ∈ onlyLeft
  have h10 : ¬ (1 : unitInterval) ≤ 0 := by
    change ¬ (1 : ℝ) ≤ 0
    exact not_le_of_gt zero_lt_one
  by_cases h : e = 1 <;> simp [draws, onlyLeft, h, h10]

example {p q : unitInterval} (hpq : p ≤ q) :
    graph.cluster (retainedLabels draws p) false ⊆ graph.cluster (retainedLabels draws q) false :=
  graph.cluster_retainedLabels_mono draws false hpq

-- The traversals by `g` and `g⁻¹` use the very same label, even in a noncommutative group.
example {Γ : Type*} [Group Γ] (S : Finset Γ) (x g : Γ) (hg : g ∈ S) (hgi : g⁻¹ ∈ S) :
    (⟨s(x, x * g), ⟨x, g, hg, rfl⟩⟩ : CayleyLabel S) =
      ⟨s(x * g, x), ⟨x * g, g⁻¹, hgi, by simp [mul_assoc]⟩⟩ :=
  Subtype.ext Sym2.eq_swap

example {Γ : Type*} [Group Γ] (x : Γ) :
    ∃! e : CayleyLabel ({1} : Finset Γ), (cayley ({1} : Finset Γ)).ends e = s(x, x) := by
  simpa only [mul_one] using
    cayley_existsUnique_label ({1} : Finset Γ) x 1 (Finset.mem_singleton_self _)

example {Γ : Type*} [Group Γ] : (cayley ({1} : Finset Γ)).fullGraph = ⊥ := by
  simpa only [cayley_fullGraph, Finset.coe_singleton] using
    (SimpleGraph.mulCayley_singleton_one (M := Γ))

end LabelledBondPercolationTest
