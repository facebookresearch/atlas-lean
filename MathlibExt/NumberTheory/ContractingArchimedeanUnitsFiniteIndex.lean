/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic

/-!
# Contracting units at the other infinite places

Drop one archimedean place from the logarithmic matrix. Each row has negative entries
off the diagonal and positive sum, the latter by the omitted strictly negative entry
and the product formula. Its determinant is therefore nonzero.
-/

namespace MathlibExt.NumberTheory
open Matrix NumberField NumberField.Units InfinitePlace
open NumberField.Units.dirichletUnitTheorem

private lemma positiveRows {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (neg : ∀ i j, i ≠ j → M i j < 0) (pos : ∀ i, 0 < ∑ j, M i j) : M.det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag; intro i
  have absSum : ∑ j ∈ Finset.univ.erase i, ‖M i j‖ = -∑ j ∈ Finset.univ.erase i, M i j := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j hj
    exact abs_of_neg (neg i j (Finset.ne_of_mem_erase hj).symm)
  have sum := Finset.sum_erase_add (s := Finset.univ) (fun j ↦ M i j) (Finset.mem_univ i)
  rw [absSum,Real.norm_eq_abs]; linarith [pos i,le_abs_self (M i i)]

/-- **Archimedean contraction away from one place detects a finite-index family of units.**
Give one unit for each infinite place of a number field. If the unit assigned to each
place has absolute value less than one at every other infinite place, the units in the
family generate a finite-index subgroup of the full group of integral units.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 24,
Lemma 24.7, p. 4, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes24.pdf>.
The units are taken in the number field whose infinite places index them, as in the proof. -/
public theorem contracting_archimedean_units_finite_index (K : Type*) [Field K] [NumberField K]
    (u : InfinitePlace K → (𝓞 K)ˣ) (h : ∀ v w : InfinitePlace K, w ≠ v → w (u v : K) < 1) :
    (Subgroup.closure (Set.range u)).FiniteIndex := by
  classical
  let W := {v : InfinitePlace K // v ≠ w₀}
  let e := equivFinRank K
  let U (i : Fin (Units.rank K)) := u (e i).val
  let M : Matrix W W ℝ := fun i j ↦ logEmbedding K (Additive.ofMul (u i.val)) j
  have off (v w : InfinitePlace K) (ne : w≠v) : (w.mult:ℝ)*Real.log (w (u v:K))<0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast w.mult_pos)
      (Real.log_neg (Units.pos_at_place ..) (h _ _ ne))
  have dM : M.det≠0 := positiveRows M (fun i j ne ↦ off _ _ (fun h ↦ ne (Subtype.ext h.symm))) (by
    intro i; change 0 < ∑ j, logEmbedding K (Additive.ofMul (u i.val)) j
    rw [sum_logEmbedding_component,neg_mul]; exact neg_pos.mpr (off _ _ i.prop.symm))
  have rank : IsMaxRank U := regOfFamily_ne_zero_iff.mp (by
    rw [regOfFamily_eq_det',abs_ne_zero]
    simp only [U,e,Equiv.apply_symm_apply]; exact dM)
  let := isMaxRank_iff_closure_finiteIndex.mp rank
  apply Subgroup.finiteIndex_of_le (H := Subgroup.closure (Set.range U))
  exact Subgroup.closure_mono (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)

end MathlibExt.NumberTheory
