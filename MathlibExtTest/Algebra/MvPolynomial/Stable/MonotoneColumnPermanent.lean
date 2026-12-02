/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.MvPolynomial.Stable.MonotoneColumnPermanent

namespace Matrix

private def decreasing : Matrix (Fin 2) (Fin 2) ℝ := !![2, 2; -1, 1]

private def increasing : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 2, 2]

/-- The multivariate API applies to signed entries and independently chosen variables. -/
private theorem decreasing_eval_ne_zero :
    MvPolynomial.eval ![Complex.I, 2 * Complex.I]
      (MvPolynomial.map (algebraMap ℝ ℂ) (Matrix.permanent (fun i j =>
        MvPolynomial.X j + MvPolynomial.C (decreasing i j)))) ≠ 0 := by
  have h : ∀ j, Antitone (fun i => decreasing i j) := by
    intro j
    rw [Fin.antitone_iff_succ_le]
    intro i
    fin_cases i
    fin_cases j <;> norm_num [decreasing]
  apply (isRealStable_permanent_add_column_vars_of_antitone decreasing h).2
  intro j
  fin_cases j <;> norm_num [Complex.mul_im]

/-- The diagonal API certifies a concrete strictly increasing, signed matrix. -/
private theorem increasing_realRooted :
    (((increasing.map Polynomial.C + Matrix.of fun _ _ => Polynomial.X).permanent :
      Polynomial ℝ).map (algebraMap ℝ ℂ)).IsRealRooted := by
  apply isRealRooted_permanent_add_X_of_monotone
  intro j
  rw [Fin.monotone_iff_le_succ]
  intro i
  fin_cases i
  fin_cases j <;> norm_num [increasing]

/-- This concrete application has a root, so the real-rootedness check is nonvacuous. -/
private theorem increasing_zero_mem_roots :
    0 ∈ (((increasing.map Polynomial.C + Matrix.of fun _ _ => Polynomial.X).permanent :
      Polynomial ℝ).map (algebraMap ℝ ℂ)).roots := by
  have hperms : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hexpand :
      (increasing.map Polynomial.C + Matrix.of fun _ _ => Polynomial.X).permanent =
        (-1 + Polynomial.X) * (2 + Polynomial.X) +
          (2 + Polynomial.X) * (1 + Polynomial.X) := by
    simp [Matrix.permanent, hperms, hne, Fin.prod_univ_two, increasing, Polynomial.C_ofNat]
  rw [hexpand]
  apply (Polynomial.mem_roots ?_).mpr
  · norm_num
  · intro hzero
    have he := congrArg (Polynomial.eval (1 : ℂ)) hzero
    norm_num at he

/-- For zero rows and columns the permanent is the constant polynomial one. -/
private theorem empty_realRooted :
    (1 : Polynomial ℂ).IsRealRooted := by
  let A : Matrix (Fin 0) (Fin 0) ℝ := fun i _ => Fin.elim0 i
  simpa only [Matrix.permanent_isEmpty, Polynomial.map_one] using
    isRealRooted_permanent_add_X_of_monotone A (fun j => Fin.elim0 j)

/-- The identity matrix is outside the increasing-column hypothesis. -/
private theorem identity_not_monotone :
    ¬ ∀ j, Monotone (fun i => (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
  intro h
  have h01 := h 0 (show (0 : Fin 2) ≤ 1 by decide)
  norm_num [Matrix.one_apply] at h01

end Matrix
