/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TreeSteinerCubic
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subtree and gradient tests

Three leaves of the claw span three edges, not two. On a three-vertex path, a nonzero complex
critical point distinguishes the bilinear distance form from a Hermitian form. Neither equation
in the critical-point criterion suffices on its own.
-/

open MvPolynomial Finset SimpleGraph
namespace SimpleGraph.TreeSteiner.Examples

private lemma chosen {V : Type*} {T : SimpleGraph V} (h : T.IsTree) {i j : V}
    (w : T.Walk i j) (hw : w.IsPath) : (h.connected.exists_path_of_dist i j).choose = w :=
  congrArg Subtype.val ((h.isAcyclic.subsingleton_path i j).elim
    ⟨_, (h.connected.exists_path_of_dist i j).choose_spec.1⟩ ⟨w, hw⟩)

private abbrev claw := starGraph (0 : Fin 4)
private lemma claw_edges (a b : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) : claw.Adj a 0 ∧ claw.Adj 0 b := by
  simp [claw, starGraph, ha, Ne.symm hb]

private def via (a b : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) : claw.Walk a b :=
  .cons (claw_edges _ _ ha hb).1 (.cons (claw_edges _ _ ha hb).2 .nil)

private lemma via_path {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (via a b ha hb).IsPath := by simp [Walk.isPath_def, via, ha, Ne.symm hb, hab]

private lemma claw_three : tripleDistance (isTree_starGraph (0 : Fin 4)) 1 2 3 = 3 := by
  let h := isTree_starGraph (0 : Fin 4)
  unfold tripleDistance
  rw [chosen h _ (via_path (a := 1) (b := 2) (by decide) (by decide) (by decide)),
    chosen h _ (via_path (a := 1) (b := 3) (by decide) (by decide) (by decide))]
  norm_num [via, Finset.insert_union, Sym2.eq_iff]

-- Repeated terminals still count the full path between the two distinct leaves.
example : tripleDistance (isTree_starGraph (0 : Fin 4)) 1 2 2 = 2 := by
  let h := isTree_starGraph (0 : Fin 4)
  unfold tripleDistance
  rw [chosen h _ (via_path (a := 1) (b := 2) (by decide) (by decide) (by decide))]
  norm_num [via, Finset.insert_union, Sym2.eq_iff]

private abbrev P := pathGraph 3
private lemma treeP : P.IsTree := isTree_pathGraph_add_one 2
private def pw : P.Walk 0 2 := .cons (v := 1) (by decide) (.cons (by decide) .nil)
private lemma d02 : P.dist 0 2 = 2 := by
  have hw : pw.IsPath := by simp [Walk.isPath_def, pw]
  have h := (treeP.connected.exists_path_of_dist 0 2).choose_spec.2
  rw [chosen treeP pw hw] at h
  exact h.symm

private def D : Matrix (Fin 3) (Fin 3) ℕ := !![0, 1, 2; 1, 0, 1; 2, 1, 0]
private lemma distance_table (i j : Fin 3) : P.dist i j = D i j := by
  have h01 := dist_eq_one_iff_adj.mpr (by decide : P.Adj 0 1)
  have h12 := dist_eq_one_iff_adj.mpr (by decide : P.Adj 1 2)
  have h10 := dist_eq_one_iff_adj.mpr (by decide : P.Adj 1 0)
  have h21 := dist_eq_one_iff_adj.mpr (by decide : P.Adj 2 1)
  have h20 : P.dist 2 0 = 2 := (SimpleGraph.dist_comm (G := P)).trans d02
  fin_cases i <;> fin_cases j <;> simp [D, h01, h10, h12, h21, h20, d02]

private def IsCritical (x : Fin 3 → ℂ) := ∀ i, MvPolynomial.eval x (pderiv i (cubic treeP)) = 0
private lemma criterion (x : Fin 3 → ℂ) : IsCritical x ↔
    (∑ i, x i) = 0 ∧ (∑ i, ∑ j, (D i j : ℂ) * x i * x j) = 0 := by
  simpa only [IsCritical, distance_table] using (cubic_factor_and_critical treeP).2 (by decide) x

private def z : Fin 3 → ℂ := ![1, -1 - Complex.I, Complex.I]
example : z ≠ 0 ∧ IsCritical z := by
  refine ⟨fun e ↦ one_ne_zero (α := ℂ) (congrFun e 0), (criterion z).2 ?_⟩
  norm_num [Fin.sum_univ_three, z, D]
  ring_nf
  simp [Complex.I_sq]

example : ¬IsCritical ![1, -1, 0] ∧ ¬IsCritical ![1, 0, 0] := by
  norm_num [criterion, Fin.sum_univ_three, D]

example : MvPolynomial.eval (fun _ ↦ (1 : ℂ)) (cubic treeP) = 36 := by
  rw [(cubic_factor_and_critical treeP).1]
  norm_num [Fin.sum_univ_three, distance_table, D]

end SimpleGraph.TreeSteiner.Examples
