/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.PlanarTraceCrossing
import Mathlib.Tactic.NormNum

/-!
# Tests for eigenvalues of a planar matrix family crossing the imaginary axis

The family `J p = !![p, -1; 1, p]` has `tr J p = 2 p` and `det J p = p² + 1`, with eigenvalues
`p ± i`. At `p₀ = 0` the trace changes sign, so `J p` is Hurwitz for `p < 0` near `0` and is not
for `p > 0` near `0`, and the eigenvalues of `J 0` are purely imaginary.
-/

namespace DomainsTest.Biology.Dynamics.PlanarTraceCrossing

open Filter Topology Matrix
open Domains.Biology.Dynamics.PlanarTraceCrossing

private def J (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![p, -1; 1, p]

private theorem J_trace (p : ℝ) : (J p).trace = 2 * p := by
  simp [J, Matrix.trace_fin_two]
  ring

private theorem J_det (p : ℝ) : (J p).det = p ^ 2 + 1 := by
  simp [J, Matrix.det_fin_two]
  ring

private theorem J_continuous : Continuous J := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [J] <;> fun_prop

private theorem J_neg : ∀ᶠ p in 𝓝[<] (0 : ℝ), (J p).trace < 0 := by
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [J_trace]
  linarith [Set.mem_Iio.1 hp]

private theorem J_pos : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < (J p).trace := by
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [J_trace]
  linarith [Set.mem_Ioi.1 hp]

private theorem J_det_pos : 0 < (J 0).det := by rw [J_det]; norm_num

private theorem J_trace_zero : (J 0).trace = 0 := by rw [J_trace]; norm_num

-- For `p < 0` near `0`, `J p` is Hurwitz.
example : ∀ᶠ p in 𝓝[<] (0 : ℝ), (J p).IsHurwitz :=
  (eigenvalues_cross_imaginaryAxis J_continuous.continuousAt J_det_pos J_trace_zero J_neg
    J_pos).2.1

-- For `p > 0` near `0`, `J p` is not Hurwitz.
example : ∀ᶠ p in 𝓝[>] (0 : ℝ), ¬ (J p).IsHurwitz :=
  (eigenvalues_cross_imaginaryAxis J_continuous.continuousAt J_det_pos J_trace_zero J_neg
    J_pos).2.2.1.mono fun _ h => h.1

-- The eigenvalues of `J 0` are purely imaginary and nonzero.
example : ∀ w ∈ spectrum ℂ ((J 0).map (algebraMap ℝ ℂ)), w.re = 0 ∧ w.im ≠ 0 :=
  (eigenvalues_cross_imaginaryAxis J_continuous.continuousAt J_det_pos J_trace_zero J_neg
    J_pos).2.2.2

end DomainsTest.Biology.Dynamics.PlanarTraceCrossing
