/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Numerical.ThreePointForwardDifference
import MathlibExt.Analysis.Polynomial.DividedDifferences

open MetaMathlibExt Polynomial Set
open scoped Polynomial Topology

noncomputable section

private def kinkedCubic (t : ℝ) : ℝ := if t < 0 then t else t ^ 3 + 2 * t

private theorem kinkedCubic_eqOn : EqOn kinkedCubic (fun t ↦ t ^ 3 + 2 * t) (Icc 0 4) := by
  intro t ht
  simp [kinkedCubic, not_lt.mpr ht.1]

private theorem kinkedCubic_contDiffOn : ContDiffOn ℝ 3 kinkedCubic (Icc 0 4) :=
  ((contDiff_id.pow 3).add (contDiff_const.mul contDiff_id)).contDiffOn.congr kinkedCubic_eqOn

private theorem kinkedCubic_hasDerivWithinAt : HasDerivWithinAt kinkedCubic 2 (Icc 0 4) 0 := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3 + 2 * t) 2 0 := by
    have hc : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 2
    have hp₃ : HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 0 := by
      simpa using hasDerivAt_pow 3 (0 : ℝ)
    simpa only [zero_add] using hp₃.fun_add hc
  exact hp.hasDerivWithinAt.congr_of_mem kinkedCubic_eqOn (by norm_num)

-- The samples (0, 12, 72) at (0, 2, 4) give Newton coefficients (0, 6, 6).
-- Thus the interpolant is 6t + 6t(t − 2), with slope −6 at 0.
example : deriv (Lagrange.evalInterpolant ![(0 : ℝ), 2, 4] kinkedCubic) 0 = -6 := by
  let nodes : Fin 3 → ℝ := ![0, 2, 4]
  have hinj : Function.Injective nodes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [nodes] at hij <;> rfl
  let a := Lagrange.dividedDifferences (n := 2) nodes hinj kinkedCubic
  have h₀ : a.val 0 = 0 := by
    simpa [nodes, kinkedCubic] using Lagrange.dividedDifferences_zero nodes hinj kinkedCubic
  have h₁ : a.val 1 = 6 := by
    have h := Lagrange.dividedDifferences_one (n := 1) nodes hinj kinkedCubic
    norm_num [nodes, kinkedCubic] at h
    exact h
  let q : ℝ[X] := C 6 * X ^ 2 - C 6 * X
  have h₂ : a.val 2 = 6 := by
    refine (a.property.1 2 q (by dsimp [q]; compute_degree!) ?_).trans ?_
    · intro j _
      fin_cases j <;> norm_num [nodes, kinkedCubic, q]
    · norm_num [q, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X]
  have hq : Lagrange.evalInterpolant nodes kinkedCubic = q.eval := by
    funext t
    have hi₀ : Finset.Iio (0 : Fin 3) = ∅ := by decide
    have hi₁ : Finset.Iio (1 : Fin 3) = {0} := by decide
    have hi₂ : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
    rw [a.property.2 t, Fin.sum_univ_three, h₀, h₁, h₂]
    simp [hi₀, hi₁, hi₂, nodes, q]
    ring
  change deriv (Lagrange.evalInterpolant nodes kinkedCubic) 0 = -6
  rw [hq, Polynomial.deriv]
  norm_num [q, derivative_sub, derivative_C_mul, derivative_pow]

-- The right derivative is 2 and the quotient is −6, so the correction is +8.
example (ξ : ℝ) (hξ : ξ ∈ Ioo 0 4) :
    derivWithin kinkedCubic (Icc 0 4) 0 -
      (-3 * kinkedCubic 0 + 4 * kinkedCubic 2 - kinkedCubic 4) / 4 = 8 ∧
    (2 : ℝ) ^ 2 / 3 * iteratedDeriv 3 kinkedCubic ξ = 8 := by
  constructor
  · rw [kinkedCubic_hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) _ (by norm_num))]
    norm_num [kinkedCubic]
  · have hEq : kinkedCubic =ᶠ[𝓝 ξ] (fun t ↦ t ^ 3 + 2 * t) :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds_iff.mpr hξ) kinkedCubic_eqOn
    have hpow : ContDiff ℝ 3 (fun t : ℝ ↦ t ^ 3) := contDiff_id.pow 3
    have hlin : ContDiff ℝ 3 (fun t : ℝ ↦ 2 * t) := contDiff_const.mul contDiff_id
    have hlin₃ : iteratedDeriv 3 (fun t : ℝ ↦ 2 * t) ξ = 0 := calc
      _ = 2 * iteratedDeriv 3 id ξ := iteratedDeriv_const_mul_field 2 id
      _ = 0 := by norm_num [iteratedDeriv_id]
    rw [hEq.iteratedDeriv_eq 3, iteratedDeriv_fun_add hpow.contDiffAt hlin.contDiffAt, hlin₃]
    norm_num [iteratedDeriv_pow]

-- The left slope is 1, so the totalized two-sided derivative is 0, not the right slope 2.
example : derivWithin kinkedCubic (Icc 0 4) 0 = 2 ∧ deriv kinkedCubic 0 = 0 := by
  have hposU : UniqueDiffWithinAt ℝ (Icc 0 4) (0 : ℝ) :=
    uniqueDiffOn_Icc (by norm_num) _ (by norm_num)
  have hpos := kinkedCubic_hasDerivWithinAt.derivWithin hposU
  refine ⟨hpos, deriv_zero_of_not_differentiableAt ?_⟩
  intro hd
  have hneg : HasDerivWithinAt kinkedCubic 1 (Icc (-1) 0) 0 := by
    refine (hasDerivWithinAt_id (0 : ℝ) (Icc (-1) 0)).congr_of_mem ?_ (by norm_num)
    intro t ht
    rcases lt_or_eq_of_le ht.2 with h | rfl
    · simp [kinkedCubic, h]
    · norm_num [kinkedCubic]
  have hnegU : UniqueDiffWithinAt ℝ (Icc (-1) 0) (0 : ℝ) :=
    uniqueDiffOn_Icc (by norm_num) _ (by norm_num)
  have hright := hd.hasDerivAt.hasDerivWithinAt.derivWithin hposU
  have hleft := hd.hasDerivAt.hasDerivWithinAt.derivWithin hnegU
  rw [hpos] at hright
  rw [hneg.derivWithin hnegU] at hleft
  have he := hright.trans hleft.symm
  norm_num at he

-- At x = 1, h = 2, the samples of t² are 1, 9, 25. The quotient is the exact slope 2.
example :
    derivWithin (fun t : ℝ ↦ t ^ 2) (Icc 1 5) 1 = (-3 * 1 + 4 * 9 - 25 : ℝ) / 4 ∧
    ∀ ξ : ℝ, iteratedDeriv 3 (fun t : ℝ ↦ t ^ 2) ξ = 0 := by
  constructor
  · rw [(hasDerivAt_pow 2 (1 : ℝ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num) _ (by norm_num))]
    norm_num
  · intro ξ
    norm_num [iteratedDeriv_pow]

-- The theorem can be applied at a boundary where smoothness is only one-sided.
example : deriv (Lagrange.evalInterpolant ![(0 : ℝ), 2, 4] kinkedCubic) 0 = -6 ∧
    ∃ ξ ∈ Ioo (0 : ℝ) 4, derivWithin kinkedCubic (Icc 0 4) 0 =
      -6 + 4 / 3 * iteratedDeriv 3 kinkedCubic ξ := by
  have hf := kinkedCubic_contDiffOn
  have h := three_point_forward_difference (f := kinkedCubic) (x := 0) (h := 2)
    (by norm_num) (by norm_num; exact hf)
  norm_num [kinkedCubic] at h ⊢
  exact h
