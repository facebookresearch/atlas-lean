/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.Numerical.ThreePointForwardDifference

open MetaMathlibExt Polynomial Set
open scoped Polynomial Topology

noncomputable section

private def kinkedCubic (t : ℝ) : ℝ := if t < 0 then t else t ^ 3

private theorem kinkedCubic_eqOn : EqOn kinkedCubic (fun t ↦ t ^ 3) (Icc 0 4) := by
  intro t ht
  simp [kinkedCubic, not_lt.mpr ht.1]

private theorem kinkedCubic_contDiffOn : ContDiffOn ℝ 3 kinkedCubic (Icc 0 4) :=
  (contDiff_id.pow 3).contDiffOn.congr kinkedCubic_eqOn

private theorem kinkedCubic_hasDerivWithinAt : HasDerivWithinAt kinkedCubic 0 (Icc 0 4) 0 := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 0 := by
    simpa using (hasDerivAt_pow 3 (0 : ℝ))
  exact hp.hasDerivWithinAt.congr_of_mem kinkedCubic_eqOn (by norm_num)

-- The samples at 0, 2, 4 are 0, 8, 64. The quadratic 6t² − 8t fits them and has slope −8 at 0.
example : deriv ((Lagrange.interpolate Finset.univ ![(0 : ℝ), 2, 4]
    ![0, 8, 64]).eval) 0 = -8 := by
  let q : ℝ[X] := C 6 * X ^ 2 - C 8 * X
  have hq : q = Lagrange.interpolate Finset.univ ![(0 : ℝ), 2, 4] ![0, 8, 64] := by
    apply Lagrange.eq_interpolate_of_eval_eq _
    · apply Function.Injective.injOn
      intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num at hij <;> rfl
    · norm_num
      dsimp [q]
      compute_degree!
    · intro i _
      fin_cases i <;> norm_num [q]
  rw [← hq, Polynomial.deriv]
  norm_num [q, derivative_sub, derivative_C_mul, derivative_pow]

-- The exact correction at step 2 is +8. No particular choice of the interior point is needed.
example (ξ : ℝ) (hξ : ξ ∈ Ioo 0 4) :
    derivWithin kinkedCubic (Icc 0 4) 0 -
      (-3 * kinkedCubic 0 + 4 * kinkedCubic 2 - kinkedCubic 4) / 4 = 8 ∧
    (2 : ℝ) ^ 2 / 3 * iteratedDeriv 3 kinkedCubic ξ = 8 := by
  constructor
  · rw [kinkedCubic_hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) _ (by norm_num))]
    norm_num [kinkedCubic]
  · have hEq : kinkedCubic =ᶠ[𝓝 ξ] (fun t ↦ t ^ 3) :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds_iff.mpr hξ) kinkedCubic_eqOn
    rw [hEq.iteratedDeriv_eq 3]
    norm_num [iteratedDeriv_pow]

-- The other side has slope 1, so replacing the right derivative by a two-sided one is invalid.
example : ¬ DifferentiableAt ℝ kinkedCubic 0 := by
  intro hd
  have hneg : HasDerivWithinAt kinkedCubic 1 (Icc (-1) 0) 0 := by
    refine (hasDerivWithinAt_id (0 : ℝ) (Icc (-1) 0)).congr_of_mem ?_ (by norm_num)
    intro t ht
    rcases lt_or_eq_of_le ht.2 with h | rfl
    · simp [kinkedCubic, h]
    · norm_num [kinkedCubic]
  have hposU : UniqueDiffWithinAt ℝ (Icc 0 4) (0 : ℝ) :=
    uniqueDiffOn_Icc (by norm_num) _ (by norm_num)
  have hnegU : UniqueDiffWithinAt ℝ (Icc (-1) 0) (0 : ℝ) :=
    uniqueDiffOn_Icc (by norm_num) _ (by norm_num)
  have hright := hd.hasDerivAt.hasDerivWithinAt.derivWithin hposU
  have hleft := hd.hasDerivAt.hasDerivWithinAt.derivWithin hnegU
  rw [kinkedCubic_hasDerivWithinAt.derivWithin hposU] at hright
  rw [hneg.derivWithin hnegU] at hleft
  exact zero_ne_one (hright.trans hleft.symm)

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
example : deriv (Lagrange.evalInterpolant ![(0 : ℝ), 2, 4] kinkedCubic) 0 = -8 ∧
    ∃ ξ ∈ Ioo (0 : ℝ) 4, derivWithin kinkedCubic (Icc 0 4) 0 =
      -8 + 4 / 3 * iteratedDeriv 3 kinkedCubic ξ := by
  have hf := kinkedCubic_contDiffOn
  have h := three_point_forward_difference (f := kinkedCubic) (x := 0) (h := 2)
    (by norm_num) (by norm_num; exact hf)
  norm_num [kinkedCubic] at h ⊢
  exact h
