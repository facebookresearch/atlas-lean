/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.OstrowskiInertia
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Polynomial Finset Complex

private abbrev M := Matrix (Fin 3) (Fin 3) ℂ
private abbrev K := Fin (Fintype.card (Fin 3))
private def idx (i : Fin 3) : K := ⟨i.val, by simp⟩

private lemma eigs {A : M} (h : A.IsHermitian) (a b c : ℝ) (ab : b ≤ a) (bc : c ≤ b)
    (roots : A.charpoly.roots = ([((a : ℂ)), (b : ℂ), (c : ℂ)] : List ℂ)) :
    ∀ i : Fin 3, h.eigenvalues₀ (idx i) = ![a, b, c] i := by
  have sort : List.ofFn h.eigenvalues₀ = [a, b, c] := by
    rw [← h.sort_roots_charpoly_eq_eigenvalues₀, roots, Multiset.map_coe, Multiset.coe_sort]
    simp only [List.map_cons, List.map_nil]
    apply List.mergeSort_of_pairwise; simp [ab, bc, bc.trans ab]
  intro i
  have eq := congrArg (fun l : List ℝ ↦ l[i.val]!) sort
  have hi : i.val < (List.ofFn h.eigenvalues₀).length := by simp [i.isLt]
  simp only [getElem!_pos (List.ofFn h.eigenvalues₀) i.val hi, List.getElem_ofFn] at eq
  exact eq.trans (by fin_cases i <;> rfl)

private lemma diag_roots (a b c : ℂ) :
    (diagonal ![a, b, c]).charpoly.roots = ([a, b, c] : List ℂ) := by
  rw [charpoly_diagonal, roots_prod _ _ (prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)]
  simp [Fin.univ_val_map, List.ofFn_succ]

-- The congruence interchanges the endpoint coordinates. Its ordered factors are 1 for
-- the positive eigenvalue and 9 for the negative one; the zero eigenvalue remains zero.
example :
    let H : M := diagonal ![4, 0, -3]
    let S : M := !![0, 0, I; 0, 2, 0; 3, 0, 0]
    let K' := Sᴴ * H * S
    ∃ (h : H.IsHermitian) (g : K'.IsHermitian) (θ : Fin 3 → ℝ),
      (∀ i, S.toEuclideanLin.singularValues 2 ^ 2 ≤ θ i ∧
        θ i ≤ S.toEuclideanLin.singularValues 0 ^ 2 ∧
        g.eigenvalues₀ (idx i) = θ i * h.eigenvalues₀ (idx i)) ∧
      θ 0 = 1 ∧ g.eigenvalues₀ (idx 1) = 0 ∧ θ 2 = 9 := by
  intro H S K'
  have h : H.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [H, diagonal_apply]
  have unit : IsUnit S := by rw [isUnit_iff_isUnit_det]; norm_num [S, det_fin_three]
  have g : K'.IsHermitian := isHermitian_conjTranspose_mul_mul S h
  have calcK : K' = diagonal ![-27, 0, 4] := by
    ext i j; simp only [K', Matrix.mul_apply, Fin.sum_univ_succ]
    fin_cases i <;> fin_cases j <;> norm_num [H, S, diagonal_apply, conjTranspose_apply, map_ofNat]
    ring_nf; norm_num [I_sq]
  have he := eigs h 4 0 (-3) (by norm_num) (by norm_num) (by simpa [H] using diag_roots 4 0 (-3))
  have ge := eigs g 4 0 (-27) (by norm_num) (by norm_num) (by
    rw [calcK, diag_roots]; apply Multiset.coe_eq_coe.mpr
    convert List.reverse_perm ([4, 0, -27] : List ℂ) using 1 <;> norm_num)
  choose θ lower upper eq using fun i : Fin 3 ↦ h.exists_eigenvalue_congruence_factor S unit (idx i)
  change ∀ i, g.eigenvalues₀ (idx i) = θ i * h.eigenvalues₀ (idx i) at eq
  refine ⟨h, g, θ, fun i ↦ ⟨lower i, upper i, eq i⟩, ?_, by simpa using ge 1, ?_⟩
  · have t := eq 0; rw [he, ge] at t; norm_num at t; linarith
  · have t := eq 2; rw [he, ge] at t; norm_num at t; linarith
