/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence of a relaxation iteration

Let `A` be a bounded operator on a complex inner product space with `‖x - A x‖ ≤ γ ‖x‖` for some `γ ∈ [0, 1)`.
The iteration `u 0 = A f`, `u (n+1) = u n + A (f - u n)` satisfies `‖f - u n‖ ≤ γ^(n+1) ‖f‖` and hence
converges to `f`.

## Main declarations

* `ContinuousLinearMap.norm_sub_iterate_le_and_tendsto`
-/

@[expose] public section

open Filter
open scoped Topology

namespace ContinuousLinearMap

/-- If `‖x - A x‖ ≤ γ ‖x‖` with `0 ≤ γ < 1`, the iteration `u 0 = A f`, `u (n + 1) = u n + A (f - u n)`
satisfies `‖f - u n‖ ≤ γ ^ (n + 1) * ‖f‖` and `u n → f`. -/
theorem norm_sub_iterate_le_and_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (f : H) (γ : ℝ)
    (hγ : 0 ≤ γ) (hγ_lt : γ < 1)
    (u : ℕ → H)
    (hu0 : u 0 = A f)
    (hstep : ∀ n : ℕ, u (n + 1) = u n + A (f - u n))
    (hA : ∀ x : H, ‖x - A x‖ ≤ γ * ‖x‖) :
    (∀ n : ℕ, ‖f - u n‖ ≤ γ ^ (n + 1) * ‖f‖) ∧
      Tendsto u atTop (𝓝 f) := by
  have hcontract (n : ℕ) :
      ‖f - u (n + 1)‖ ≤ γ * ‖f - u n‖ := by
    calc
      ‖f - u (n + 1)‖ =
          ‖(f - u n) - A (f - u n)‖ := by
            rw [hstep n]
            congr 1
            abel
      _ ≤ γ * ‖f - u n‖ := hA (f - u n)
  have herr : ∀ n : ℕ, ‖f - u n‖ ≤ γ ^ (n + 1) * ‖f‖ := by
    intro n
    induction n with
    | zero =>
        simpa [hu0] using hA f
    | succ n ih =>
        calc
          ‖f - u (Nat.succ n)‖ ≤ γ * ‖f - u n‖ := by
            simpa only [Nat.succ_eq_add_one] using hcontract n
          _ ≤ γ * (γ ^ (n + 1) * ‖f‖) :=
            mul_le_mul_of_nonneg_left ih hγ
          _ = (γ ^ (n + 1) * γ) * ‖f‖ := by ring
          _ = γ ^ (Nat.succ n + 1) * ‖f‖ := by
            have hp :
                γ ^ (Nat.succ n + 1) = γ ^ (n + 1) * γ := by
              simpa only [Nat.succ_eq_add_one] using
                (pow_succ γ (n + 1))
            rw [hp]
  have hpow : Tendsto (fun n : ℕ => γ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hγ hγ_lt
  have hconst :
      Tendsto (fun _ : ℕ => γ * ‖f‖) atTop (𝓝 (γ * ‖f‖)) :=
    tendsto_const_nhds
  have hbound :
      Tendsto (fun n : ℕ => γ ^ (n + 1) * ‖f‖) atTop (𝓝 0) := by
    have hmul := hpow.mul hconst
    simpa [pow_succ, mul_assoc] using hmul
  refine ⟨herr, ?_⟩
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hbound) ε hε
  refine ⟨N, ?_⟩
  intro n hn
  calc
    dist (u n) f = ‖f - u n‖ := by
      rw [dist_comm, dist_eq_norm]
    _ ≤ γ ^ (n + 1) * ‖f‖ := herr n
    _ = dist (γ ^ (n + 1) * ‖f‖) 0 := by
      simp only [Real.dist_eq, sub_zero,
        abs_of_nonneg
          (mul_nonneg (pow_nonneg hγ (n + 1)) (norm_nonneg f))]
    _ < ε := hN n hn

end ContinuousLinearMap
