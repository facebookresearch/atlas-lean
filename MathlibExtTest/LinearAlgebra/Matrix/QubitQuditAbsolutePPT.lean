/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.QubitQuditAbsolutePPT
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

open Matrix Matrix.AbsolutePPT Complex
open scoped ComplexOrder

namespace MathlibExtTest.LinearAlgebra.Matrix.QubitQuditAbsolutePPT

private abbrev K := Fin 2 × Fin 2
private def four (a b c d : ℝ) : Matrix K K ℂ := diagonal fun i ↦
  ((if i.1 = 0 then if i.2 = 0 then a else b else if i.2 = 0 then c else d : ℝ) : ℂ)

private lemma four_psd {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (four a b c d).PosSemidef := by
  apply PosSemidef.diagonal; rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [*]

private lemma four_spec {a b c d : ℝ} (p : (four a b c d).IsHermitian)
    (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) :
    List.ofFn p.eigenvalues₀ = [a, b, c, d] := by
  rw [← p.sort_roots_charpoly_eq_eigenvalues₀]
  have eq : (four a b c d).charpoly.roots = {(a : ℂ), (b : ℂ), (c : ℂ), (d : ℂ)} := by
    simp [four, charpoly_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two,
      Polynomial.roots_mul, Polynomial.X_sub_C_ne_zero, Multiset.cons_swap]
  rw [eq]; simp [Multiset.sort_cons, hab, hbc, hcd, hbc.trans hab, hcd.trans hbc,
    hcd.trans (hbc.trans hab)]

-- Equality with a zero bottom eigenvalue: the normalized projection onto a three-dimensional
-- subspace is absolutely PPT. The square-root term vanishes, not just in a limiting argument.
example : let R := four (1 / 3) (1 / 3) (1 / 3) 0
    R.trace = 1 ∧
      ∀ U : unitaryGroup K ℂ, (partialTransposeRight (U.val * R * U.valᴴ)).PosSemidef := by
  intro R
  have p : R.PosSemidef := four_psd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num [R, four, trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two], ?_⟩
  apply (qubit_qudit_iff (by decide : 2 ≤ 2) p).mpr
  have sp := four_spec p.isHermitian (by norm_num) (by norm_num) (by norm_num)
  let l : Fin 4 → ℝ := p.isHermitian.eigenvalues₀
  have val : l = ![(1 / 3 : ℝ), 1 / 3, 1 / 3, 0] := by
    apply List.ofFn_injective; change List.ofFn l = [1 / 3, 1 / 3, 1 / 3, 0]; exact sp
  change l 0 ≤ l 2 + 2 * √(l 1 * l 3)
  rw [val]; norm_num

-- A pure product state is PPT in its displayed basis, but not absolutely PPT.
example : let R := four 1 0 0 0
    (partialTransposeRight R).PosSemidef ∧
      ¬ ∀ U : unitaryGroup K ℂ, (partialTransposeRight (U.val * R * U.valᴴ)).PosSemidef := by
  intro R; have p : R.PosSemidef := four_psd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, fun all ↦ ?_⟩
  · have eq : partialTransposeRight R = R := by
      ext ⟨i, j⟩ ⟨k, l⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        norm_num [partialTransposeRight, R, four, diagonal_apply]
    exact eq ▸ p
  · have bad := (qubit_qudit_iff (by decide : 2 ≤ 2) p).mp all
    have sp := four_spec p.isHermitian (by norm_num) (by norm_num) (by norm_num)
    let l : Fin 4 → ℝ := p.isHermitian.eigenvalues₀
    have val : l = ![(1 : ℝ), 0, 0, 0] := by
      apply List.ofFn_injective; change List.ofFn l = [1, 0, 0, 0]; exact sp
    change l 0 ≤ l 2 + 2 * √(l 1 * l 3) at bad
    rw [val] at bad; norm_num at bad

-- A full-rank 2 × 3 example on the nonzero square-root boundary. The middle two fives
-- do not enter the criterion: the third-smallest eigenvalue is four, not five.
example : let a : Matrix (Fin 2) (Fin 3) ℝ := !![6, 5, 5; 4, 2, 1]
    let R : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := diagonal fun i ↦ (a i.1 i.2 : ℂ)
    ∀ U : unitaryGroup (Fin 2 × Fin 3) ℂ,
      (partialTransposeRight (U.val * R * U.valᴴ)).PosSemidef := by
  intro a R
  have p : R.PosSemidef := by
    apply PosSemidef.diagonal; rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> norm_num [a]
  apply (qubit_qudit_iff (by decide : 2 ≤ 3) p).mpr
  let l : Fin 6 → ℝ := p.isHermitian.eigenvalues₀
  have val : l = ![6, 5, 5, 4, 2, 1] := by
    apply List.ofFn_injective; change List.ofFn p.isHermitian.eigenvalues₀ = [6, 5, 5, 4, 2, 1]
    rw [← p.isHermitian.sort_roots_charpoly_eq_eigenvalues₀]
    dsimp only [R]; rw [charpoly_diagonal, Polynomial.roots_prod]
    · have univ : (Finset.univ : Finset (Fin 2 × Fin 3)) =
          {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)} := by decide
      rw [univ]; norm_num [a, Multiset.cons_swap, Multiset.sort_cons]
      have reorder : (2 ::ₘ 4 ::ₘ 5 ::ₘ 5 ::ₘ 6 ::ₘ ({1} : Multiset ℝ)) =
          ([6, 5, 5, 4, 2, 1] : List ℝ) := by
        change _ = 6 ::ₘ 5 ::ₘ 5 ::ₘ 4 ::ₘ 2 ::ₘ ({1} : Multiset ℝ)
        simp only [Multiset.cons_swap]
      rw [reorder, Multiset.coe_sort, List.mergeSort_of_pairwise]
      norm_num
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  change l 0 ≤ l 4 + 2 * √(l 3 * l 5)
  rw [val]; change (6 : ℝ) ≤ 2 + 2 * √(4 * 1)
  have root : √(4 : ℝ) = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [root]

end MathlibExtTest.LinearAlgebra.Matrix.QubitQuditAbsolutePPT
