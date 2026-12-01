/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import WantedExt.Analysis.ErdosProblem1150Wanted

@[expose] public section

open scoped Polynomial

namespace MathlibExt.Analysis.ErdosProblem1150Wanted

/-! Parseval lower bound for Littlewood polynomials on the unit circle:
the maximum modulus is always at least `√(n+1)`. -/

/-- Parseval lower bound: the max is always at least `√(n+1)`. -/
theorem parseval_lower_bound (P : ℂ[X]) (n : ℕ)
    (hcoeff : ∀ i ≤ P.natDegree, P.coeff i = -1 ∨ P.coeff i = 1)
    (hdeg : P.natDegree = n) :
    ⨆ z : Metric.sphere (0 : ℂ) 1, ‖P.eval (z : ℂ)‖ ≥ Real.sqrt (n + 1) := by
  set N : ℕ := n + 1 with hN
  have hcoeff_norm : ∀ i ∈ Finset.range N, ‖P.coeff i‖ = 1 := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases hcoeff i (hdeg ▸ hi') with h | h <;> simp [h]
  have hsupport : P.support = Finset.range N := by
    ext i
    simp only [Polynomial.mem_support_iff, Finset.mem_range]
    refine ⟨fun hne => ?_, fun hi => ?_⟩
    · by_contra hle
      exact hne <| Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · have h1 : ‖P.coeff i‖ = 1 := hcoeff_norm i (Finset.mem_range.mpr hi)
      intro h; simp [h] at h1
  have hParseval : Real.circleAverage (fun z ↦ ‖P.eval z‖ ^ 2) 0 1 = (N : ℝ) := by
    rw [← P.sum_sq_norm_coeff_eq_circleAverage, hsupport]
    calc ∑ i ∈ Finset.range N, ‖P.coeff i‖ ^ 2
        = ∑ _i ∈ Finset.range N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hcoeff_norm i hi, one_pow]
      _ = (N : ℝ) := by simp
  have hdeg' : P.natDegree < N := by omega
  have htri : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖P.eval z‖ ≤ (N : ℝ) := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    calc ‖P.eval z‖
        = ‖∑ i ∈ Finset.range N, P.coeff i * z ^ i‖ := by
          rw [Polynomial.eval_eq_sum_range' hdeg']
      _ ≤ ∑ i ∈ Finset.range N, ‖P.coeff i * z ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range N, ‖P.coeff i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_pow, hz1, one_pow, mul_one]
      _ = ∑ _i ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi => hcoeff_norm i hi
      _ = (N : ℝ) := by simp
  have hbdd : BddAbove
      (Set.range fun z : Metric.sphere (0 : ℂ) 1 => ‖P.eval (z : ℂ)‖) := by
    refine ⟨(N : ℝ), ?_⟩
    rintro _ ⟨⟨z, hz⟩, rfl⟩
    exact htri z hz
  set S : ℝ := ⨆ z : Metric.sphere (0 : ℂ) 1, ‖P.eval (z : ℂ)‖ with hSdef
  have hS_nonneg : 0 ≤ S := Real.iSup_nonneg fun _ => norm_nonneg _
  have hbound_sq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖P.eval z‖ ^ 2 ≤ S ^ 2 := by
    intro z hz
    have hle : ‖P.eval z‖ ≤ S := le_ciSup_of_le hbdd ⟨z, hz⟩ le_rfl
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hCI : CircleIntegrable (fun z ↦ ‖P.eval z‖ ^ 2) 0 1 :=
    (((P.continuous).norm).pow 2).continuousOn.circleIntegrable zero_le_one
  have h_avg_le : Real.circleAverage (fun z ↦ ‖P.eval z‖ ^ 2) 0 1 ≤ S ^ 2 := by
    refine Real.circleAverage_mono_on_of_le_circle hCI ?_
    simpa [abs_one] using hbound_sq
  rw [hParseval] at h_avg_le
  have h_sqrt : Real.sqrt ((N : ℝ)) ≤ S := by
    calc Real.sqrt ((N : ℝ))
        ≤ Real.sqrt (S ^ 2) := Real.sqrt_le_sqrt h_avg_le
      _ = S := Real.sqrt_sq hS_nonneg
  calc Real.sqrt ((n : ℝ) + 1)
      = Real.sqrt ((N : ℝ)) := by rw [hN]; simp only [Nat.cast_add, Nat.cast_one]
    _ ≤ S := h_sqrt

end MathlibExt.Analysis.ErdosProblem1150Wanted
