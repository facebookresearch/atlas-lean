/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.InertiaBounds
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open SimpleGraph Finset Matrix Complex

-- Phases at one vertex give genuinely non-real edge weights on the pentagon.
private noncomputable def W : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, I, 0, 0, 1; -I, 0, -I, 0, 0; 0, I, 0, 1, 0; 0, 0, 1, 0, 1; 1, 0, 0, 1, 0]

private lemma herm : W.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W, conjTranspose_apply]

private lemma supported (i j : Fin 5) (no : ¬(cycleGraph 5).Adj i j) : W i j = 0 := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (no (by decide))

private lemma det_W : W.det = 2 := by
  rw [det_succ_row_zero]; simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty]
  simp only [det_succ_row_zero (n := 3), Fin.sum_univ_four, det_fin_three, submatrix_apply]
  norm_num [W, Fin.succAbove, Fin.ext_iff, Complex.I_mul_I]

-- Without solving a quintic: the determinant rules out zero eigenvalues, and a pair of
-- nonadjacent vertices forces at least two eigenvalues of either sign by the inertia bound.
private lemma pentagon_counts :
    let p := #{i | 0 < herm.eigenvalues i}
    let q := #{i | herm.eigenvalues i < 0}
    min p q = 2 ∧ max p q = 3 := by
  classical
  intro p q
  have nz (i : Fin 5) : herm.eigenvalues i ≠ 0 := by
    intro e; have prod := herm.det_eq_prod_eigenvalues
    rw [det_W, prod_eq_zero (mem_univ i) (by simp [e])] at prod; norm_num at prod
  have zero : #{i | herm.eigenvalues i = 0} = 0 := by simp [nz]
  have pair : (cycleGraph 5).IsIndepSet ({0, 2} : Finset (Fin 5)) := by decide
  have lo := (cycleGraph 5).indepNum_le_inertia herm supported
  have size := pair.card_le_indepNum
  simp only [zero, zero_add] at lo
  have two : ({0, 2} : Finset (Fin 5)).card = 2 := by decide
  rw [two] at size
  have part := card_filter_add_card_filter_not (s := (univ : Finset (Fin 5)))
    (fun i => 0 < herm.eigenvalues i)
  have eq : (univ.filter fun i => ¬0 < herm.eigenvalues i) =
      (univ.filter fun i => herm.eigenvalues i < 0) := by ext i; simp; grind
  rw [eq, card_univ, Fintype.card_fin] at part
  change p + q = 5 at part; change _ ≤ min p q at lo; omega

-- The ratio 3/2 certifies at least three colors even though there is no triangle.
example : (cycleGraph 5).CliqueFree 3 ∧ 3 ≤ (cycleGraph 5).chromaticNumber.toNat := by
  refine ⟨by unfold CliqueFree; decide +kernel, ?_⟩
  classical
  let p := #{i | 0 < herm.eigenvalues i}
  let q := #{i | herm.eigenvalues i < 0}
  have cnt : min p q = 2 ∧ max p q = 3 := pentagon_counts
  have h := (cycleGraph 5).inertia_ratio_le_chromaticNumber herm supported
    (by intro eq; exact I_ne_zero (congrFun (congrFun eq 0) 1))
  change 1 + max ((p : ℝ) / q) ((q : ℝ) / p) ≤ _ at h
  have cases : (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) := by omega
  by_contra! lt
  have cap : ((cycleGraph 5).chromaticNumber.toNat : ℝ) ≤ 2 := by
    exact_mod_cast (show (cycleGraph 5).chromaticNumber.toNat ≤ 2 by omega)
  rcases cases with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rw [hp, hq] at h <;> norm_num at h <;> linarith

-- On one edge with two isolated vertices the zero eigenvalues are indispensable: the
-- inertia is (1, 2, 1) and the independent set consisting of one endpoint and both isolates
-- attains the bound of three. Here use the ordinary adjacency matrix, not phase weights.
private abbrev singleEdge := SimpleGraph.fromRel (fun i j : Fin 4 => i = 0 ∧ j = 1)

open Polynomial in
private lemma edge_roots : (singleEdge.adjMatrix ℂ).charpoly.roots =
    ({0} + {0} + {1} + {-1} : Multiset ℂ) := by
  let a := singleEdge.adjMatrix ℂ
  have form : a = !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [a, adjMatrix_apply, singleEdge, fromRel_adj]
  let s : Multiset ℂ := {0} + {0} + {1} + {-1}
  suffices H : a.charpoly = (s.map fun z => X - C z).prod by
    change a.charpoly.roots = s; rw [H, roots_multiset_prod_X_sub_C]
  rw [form, Matrix.charpoly, det_succ_row_zero]
  simp only [Fin.sum_univ_four, det_fin_three, submatrix_apply, charmatrix_apply, diagonal_apply]
  norm_num [s, Fin.succAbove, Fin.ext_iff]; ring

private lemma edge_counts :
    let d := (singleEdge.isHermitian_adjMatrix ℂ).eigenvalues
    #{i | 0 < d i} = 1 ∧ #{i | d i < 0} = 1 ∧ #{i | d i = 0} = 2 := by
  intro d
  have counts (p : ℝ → Prop) [DecidablePred p] :
      #{i | p (d i)} = Multiset.countP (fun z : ℂ => p z.re) ({0} + {0} + {1} + {-1}) := by
    rw [← edge_roots, (singleEdge.isHermitian_adjMatrix ℂ).roots_charpoly_eq_eigenvalues,
      Multiset.countP_map]
    rfl
  rw [counts (0 < ·), counts (· < 0), counts (· = 0)]
  norm_num [Multiset.countP_eq_card_filter, Multiset.filter_singleton]

example : singleEdge.indepNum = 3 := by
  have hi := singleEdge.indepNum_le_inertia (singleEdge.isHermitian_adjMatrix ℂ)
    (fun i j hj => by rw [adjMatrix_apply, ite_eq_right hj])
  rw [edge_counts.1, edge_counts.2.1, edge_counts.2.2] at hi
  have ind : singleEdge.IsIndepSet ({0, 2, 3} : Finset (Fin 4)) := by decide
  have le := ind.card_le_indepNum
  rw [show ({0, 2, 3} : Finset (Fin 4)).card = 3 by decide] at le; omega
