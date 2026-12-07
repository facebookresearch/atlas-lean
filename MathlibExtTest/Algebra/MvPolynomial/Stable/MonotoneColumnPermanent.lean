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
  have hperms : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hexpand :
      (increasing.map Polynomial.C + Matrix.of fun _ _ => Polynomial.X).permanent =
        (-1 + Polynomial.X) * (2 + Polynomial.X) +
          (2 + Polynomial.X) * (1 + Polynomial.X) := by
    simp [Matrix.permanent, hperms, hne, Fin.prod_univ_two, increasing, Polynomial.C_ofNat]
  have hfact : ((increasing.map Polynomial.C + Matrix.of fun _ _ => Polynomial.X).permanent :
      Polynomial ℝ).map (algebraMap ℝ ℂ)
      = Polynomial.C 2 * Polynomial.X * (Polynomial.X + Polynomial.C 2) := by
    have h2 : (algebraMap ℝ ℂ) (2 : ℝ) = 2 := by simp
    rw [hexpand]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_neg,
      Polynomial.map_one, Polynomial.map_C, Polynomial.map_ofNat, h2, Polynomial.C_ofNat]
    ring_nf
  rw [hfact]
  have hC2 : (Polynomial.C (2 : ℂ)) ≠ 0 := Polynomial.C_ne_zero.mpr (by norm_num)
  have hX : (Polynomial.X : Polynomial ℂ) ≠ 0 := Polynomial.X_ne_zero
  have hXC : (Polynomial.X + Polynomial.C (2 : ℂ)) ≠ 0 :=
    (Polynomial.monic_X_add_C (2 : ℂ)).ne_zero
  intro z hz
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hC2 hX) hXC),
    Polynomial.roots_mul (mul_ne_zero hC2 hX), Polynomial.roots_C,
    Polynomial.roots_X, Polynomial.roots_X_add_C] at hz
  simp only [Multiset.zero_add, Multiset.mem_add, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> norm_num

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
  intro z hz
  rw [Polynomial.roots_one] at hz
  exact (Multiset.notMem_zero z hz).elim

/-- The identity matrix is outside the increasing-column hypothesis. -/
private theorem identity_not_monotone :
    ¬ ∀ j, Monotone (fun i => (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
  intro h
  have h01 := h 0 (show (0 : Fin 2) ≤ 1 by decide)
  norm_num [Matrix.one_apply] at h01

end Matrix
