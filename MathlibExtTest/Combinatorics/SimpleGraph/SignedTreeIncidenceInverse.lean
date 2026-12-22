/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.SignedTreeIncidenceInverse
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The inverse of a three-vertex signed path

The positive edge `0–1` has opposite endpoint arrows. The negative edge `1–2` has two minus
ends, so the signs of its entries do not distinguish a tail. Each cut has sides of sizes one
and two. We evaluate both branches of the tree formula and independently check all four Penrose
equations, including after reversing the arrows of either edge.
-/

open Matrix SimpleGraph SimpleGraph.SignedTree Sym2

namespace MathlibExtTest.SignedTreeIncidenceInverse

private abbrev G := pathGraph 3
private abbrev arrow (flip : Bool) : ℝ := if flip then -1 else 1

private lemma adj01 : G.Adj 0 1 := by decide
private lemma adj12 : G.Adj 1 2 := by decide
private lemma tree : G.IsTree := isTree_pathGraph_add_one 2

private def e01 : G.edgeSet := ⟨s(0, 1), adj01⟩
private def e12 : G.edgeSet := ⟨s(1, 2), adj12⟩

private lemma edges_cases : ∀ e : G.edgeSet, e = e01 ∨ e = e12 := by decide
private lemma edges_ne : e01 ≠ e12 := by decide

private def signature (e : Sym2 (Fin 3)) : Bool := decide (e = e12.val)

example : signature e01.val = false ∧ signature e12.val = true := by decide

/-- The two switches reverse the two columns independently. -/
private noncomputable def incidence (a b : Bool) : Matrix (Fin 3) G.edgeSet ℝ :=
  fun i e ↦ if e = e01 then arrow a * ![1, -1, 0] i else arrow b * ![0, -1, -1] i

private lemma signed (a b : Bool) : G.IsSignedIncidence signature (incidence a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi
    rcases edges_cases e with rfl | rfl <;> fin_cases i <;>
      simp_all [e01, e12, incidence, Subtype.ext_iff, Sym2.mem_iff]
  · intro i e hi
    rcases edges_cases e with rfl | rfl <;> fin_cases i <;> cases a <;> cases b <;>
      norm_num [e01, e12, incidence, arrow, Subtype.ext_iff, Sym2.eq_iff, Sym2.mem_iff] at *
  · intro u v h
    fin_cases u <;> fin_cases v <;> first | exact False.elim ((by decide : ¬ _) h) |
      cases a <;> cases b <;>
        norm_num [incidence, e01, e12, signature, arrow, Subtype.ext_iff, Sym2.eq_iff]

example : incidence false false 1 e12 = -1 ∧ incidence false false 2 e12 = -1 ∧
    incidence false true 1 e12 = 1 ∧ incidence false true 2 e12 = 1 := by
  norm_num [incidence, edges_ne.symm, arrow]

private lemma cut01_zero : cutSide G e01.val 0 = {0} := by
  ext i
  simp only [cutSide, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  fin_cases i <;> decide

private lemma cut01_one : cutSide G e01.val 1 = {1, 2} := by
  ext i
  simp only [cutSide, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases i <;> decide

private lemma cut12_one : cutSide G e12.val 1 = {0, 1} := by
  ext i
  simp only [cutSide, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases i <;> decide

private lemma cut12_two : cutSide G e12.val 2 = {2} := by
  ext i
  simp only [cutSide, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  fin_cases i <;> decide

private lemma chosen_eq {i j : Fin 3} (p : G.Walk i j) (hp : p.IsPath) :
    (tree.existsUnique_path i j).choose = p :=
  (tree.existsUnique_path i j).unique (tree.existsUnique_path i j).choose_spec.1 hp

private lemma sign12 : pathSign signature adj12.toWalk = -1 := by
  norm_num [pathSign, Adj.toWalk, signature, e12]

private lemma sign10 : pathSign signature adj01.symm.toWalk = 1 := by
  norm_num [pathSign, Adj.toWalk, signature, e12, Sym2.eq_iff]

/-- Outside `{0}`, the path from `1` traverses the negative edge. -/
private lemma entry_outside : (incidence false false).moorePenrose e01 2 = 1 / 3 := by
  apply (moorePenrose_entry tree (signed false false) adj01 2).trans
  have hp : adj12.toWalk.IsPath := by rw [Walk.isPath_def]; decide
  change (if 2 ∈ cutSide G e01.val 0 then _ else incidence false false 1 e01 *
    pathSign signature (tree.existsUnique_path 1 2).choose *
    ((cutSide G e01.val 0).card : ℝ) / _) = _
  rw [cut01_zero, chosen_eq _ hp, sign12]
  norm_num [incidence, arrow]

/-- Inside `{0,1}`, the negative column's `1` end contributes `-1`, not `+1`. -/
private lemma entry_inside : (incidence false false).moorePenrose e12 0 = -1 / 3 := by
  apply (moorePenrose_entry tree (signed false false) adj12 0).trans
  have hp : adj01.symm.toWalk.IsPath := by rw [Walk.isPath_def]; decide
  change (if 0 ∈ cutSide G e12.val 1 then incidence false false 1 e12 *
    pathSign signature (tree.existsUnique_path 1 0).choose *
    ((cutSide G e12.val 2).card : ℝ) / _ else _) = _
  rw [cut12_one, cut12_two, chosen_eq _ hp, sign10]
  norm_num [incidence, edges_ne.symm, arrow]

/-- Exact inverse candidate on the actual edge type, not on a separately indexed matrix. -/
private noncomputable def inverseRows (a b : Bool) : Matrix G.edgeSet (Fin 3) ℝ := fun e i ↦
  if e = e01 then arrow a * ![2/3, -1/3, 1/3] i else arrow b * ![-1/3, -1/3, -2/3] i

private lemma sum_edges (f : G.edgeSet → ℝ) : ∑ e, f e = f e01 + f e12 := by
  have hu : (Finset.univ : Finset G.edgeSet) = {e01, e12} := by decide
  rw [hu]
  simp [edges_ne]

/-- Numerical Penrose certificate, with no use of the tree entry formula. -/
private lemma penrose (a b : Bool) : IsMoorePenroseInverse (incidence a b) (inverseRows a b) := by
  have hLeft : inverseRows a b * incidence a b = 1 := by
    ext e f
    rcases edges_cases e with rfl | rfl <;> rcases edges_cases f with rfl | rfl <;>
      cases a <;> cases b <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, incidence, inverseRows, arrow,
        Matrix.one_apply, edges_ne, edges_ne.symm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hLeft, Matrix.mul_one]
  · rw [hLeft, Matrix.one_mul]
  · ext i j
    fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
      norm_num [Matrix.transpose_apply, Matrix.mul_apply, sum_edges, incidence, inverseRows, arrow,
        edges_ne.symm]
  · rw [hLeft, Matrix.transpose_one]

private lemma inverse_eq (a b : Bool) : (incidence a b).moorePenrose = inverseRows a b :=
  (penrose a b).eq_moorePenrose.symm

private lemma numerical_rows :
    (incidence false false).moorePenrose e01 = ![2/3, -1/3, 1/3] ∧
    (incidence false false).moorePenrose e12 = ![-1/3, -1/3, -2/3] := by
  constructor <;> funext i <;> simp [inverse_eq, inverseRows, edges_ne.symm, arrow]

example (a b : Bool) :
    (incidence a (!b)).moorePenrose e01 = (incidence a b).moorePenrose e01 ∧
    (incidence a (!b)).moorePenrose e12 = -(incidence a b).moorePenrose e12 := by
  constructor <;> funext i <;> cases b <;> simp [inverse_eq, inverseRows, edges_ne.symm, arrow]

example (a b : Bool) :
    (incidence (!a) b).moorePenrose e01 = -(incidence a b).moorePenrose e01 ∧
    (incidence (!a) b).moorePenrose e12 = (incidence a b).moorePenrose e12 := by
  constructor <;> funext i <;> cases a <;> simp [inverse_eq, inverseRows, edges_ne.symm, arrow]

/-- At `(0–1,2)`, dropping the path sign gives `-1/3`; counting the same side gives `2/3`. -/
private lemma wrong_entry_controls :
    let z := (incidence false false).moorePenrose e01 2
    let n := incidence false false 1 e01
    let opp : ℝ := (cutSide G e01.val 0).card
    let same : ℝ := (cutSide G e01.val 1).card
    z ≠ n * opp / Fintype.card (Fin 3) ∧
    z ≠ n * pathSign signature adj12.toWalk * same / Fintype.card (Fin 3) := by
  norm_num [numerical_rows.1, incidence, arrow, sign12, cut01_zero, cut01_one]

end MathlibExtTest.SignedTreeIncidenceInverse
