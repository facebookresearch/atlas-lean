/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Actuarial.CappedLossLayer
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stop-loss premiums on an arithmetic lattice

There is no possible lattice loss strictly between two adjacent lattice retentions. A loss at
or below the lower retention pays neither call; one at or above the upper retention accounts
for the full step between them.

R. Kaas and J. Dhaene's 2011 [cheatsheet](https://www1feb-uva.nl/ke/act/people/kaas/Recap123456.pdf)
for *Modern Actuarial Risk Theory* has two entries headed “Stop-loss premiums”.
Sheet 1 defines the transform by expected excess loss; sheet 2 gives
`π(k) = π(k - 1) - [1 - F(k - 1)]` for the integer-valued aggregate loss. The result for
arbitrary positive lattice spacing below is a deduction from the payoff, not a formula quoted
from the cheatsheet.
-/

public section

namespace Domains.Economics.Actuarial

open MathlibExt.Probability.Finance.OptionPayoffs MeasureTheory

/-- For real spacing `h > 0`, a loss `s` that is a natural multiple of `h`, and a natural
index `j`, the call at `j * h` minus the call at `(j + 1) * h` pays `h` if `j * h < s`
and zero otherwise. -/
theorem callPayoff_sub_succ_of_mem_lattice {h s : ℝ} (hh : 0 < h)
    (hs : ∃ n : ℕ, s = n * h) (j : ℕ) :
    europeanCallPayoff s (j * h) - europeanCallPayoff s ((j + 1 : ℝ) * h) =
      if j * h < s then h else 0 := by
  obtain ⟨n, rfl⟩ := hs
  have hstep : (j + 1 : ℝ) * h = j * h + h := by rw [add_mul, one_mul]
  by_cases hjn : j < n
  · have hlt := mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ).mpr hjn) hh
    have hnext : (j + 1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hjn
    have hle := mul_le_mul_of_nonneg_right hnext hh.le
    rw [ite_eq_left hlt, europeanCallPayoff, europeanCallPayoff,
      max_eq_left (sub_nonneg.mpr hlt.le), max_eq_left (sub_nonneg.mpr hle), hstep]
    abel
  · have hle := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (le_of_not_gt hjn)) hh.le
    rw [ite_eq_right (not_lt.mpr hle), europeanCallPayoff, europeanCallPayoff,
      max_eq_right (sub_nonpos.mpr hle), hstep, max_eq_right (by linarith), sub_self]

/-- Let `S` be a real loss integrable under the probability measure `μ`, and let `h > 0`.
If almost every `S ω` is a natural multiple of `h`, then for every natural `j` the expected
excess loss at `(j + 1) * h` equals that at `j * h` minus `h` times the probability that
`S` strictly exceeds `j * h`. -/
theorem stopLossTransform_succ_of_mem_lattice {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → ℝ} (hS : Integrable S μ)
    {h : ℝ} (hh : 0 < h) (hs : ∀ᵐ ω ∂μ, ∃ n : ℕ, S ω = n * h) (j : ℕ) :
    stopLossTransform μ S ((j + 1 : ℝ) * h) =
      stopLossTransform μ S (j * h) - h * μ.real {ω | j * h < S ω} := by
  classical
  let d := (j : ℝ) * h
  let u := (j + 1 : ℝ) * h
  let tail := {ω | d < S ω}
  have ht : NullMeasurableSet tail μ := hS.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  change stopLossTransform μ S u = stopLossTransform μ S d - h * μ.real tail
  suffices hd : stopLossTransform μ S d - stopLossTransform μ S u = h * μ.real tail by
    linarith only [hd]
  calc
    _ = ∫ ω, europeanCallPayoff (S ω) d - europeanCallPayoff (S ω) u ∂μ :=
      (integral_sub (integrable_callPayoff hS d) (integrable_callPayoff hS u)).symm
    _ = ∫ ω, tail.indicator (fun _ ↦ h) ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs] with ω hω
      simpa only [tail, Set.indicator_apply, Set.mem_ofPred_eq, d, u] using
        callPayoff_sub_succ_of_mem_lattice hh hω j
    _ = _ := by rw [integral_indicator₀ ht, setIntegral_const, smul_eq_mul, mul_comm]

end Domains.Economics.Actuarial
