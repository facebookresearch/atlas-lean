/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.ConvergentSeries
import Mathlib.Topology.Algebra.Order.Floor

open scoped Nat

@[expose] public section

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables

/-! The multivariate geometric series `∑ₘ zᵐ`, all of whose coefficients are `1`, has a Cauchy
bound, so it is the Taylor series of a convergent germ. -/

example (n : ℕ) : HasCauchyBound (fun _ => (1 : ℂ) : MvPowerSeries (Fin n) ℂ) :=
  ⟨1, 1, one_pos, fun m => by
    change ‖(1 : ℂ)‖ * (1 : ℝ) ^ m.degree ≤ 1
    simp⟩

example (n : ℕ) : ∃ g : holomorphicGerms n,
    holomorphicGerms.taylorMap g = (fun _ => (1 : ℂ) : MvPowerSeries (Fin n) ℂ) :=
  holomorphicGerms.mem_range_taylorMap_iff.2 ⟨1, 1, one_pos, fun m => by
    change ‖(1 : ℂ)‖ * (1 : ℝ) ^ m.degree ≤ 1
    simp⟩

/-! A series whose coefficients grow like `|m|!` has no Cauchy bound, so it is not the Taylor
series of any convergent germ (here in one variable, for simplicity of the estimate). -/

example : ¬ HasCauchyBound
    (fun m => ((m.degree)! : ℂ) : MvPowerSeries (Fin 1) ℂ) := by
  rintro ⟨C, r, hr, h⟩
  -- along the multi-indices `k • e₀`, `k! r^k ≤ C` for all `k`, which is impossible
  have hk : ∀ k : ℕ, ((k)! : ℝ) * r ^ k ≤ C := fun k => by
    have h' := h (Finsupp.single 0 k)
    change ‖(((Finsupp.single (0 : Fin 1) k).degree)! : ℂ)‖ *
      r ^ (Finsupp.single (0 : Fin 1) k).degree ≤ C at h'
    simpa using h'
  have hC : 1 ≤ C := by simpa using hk 0
  have hev : ∀ k : ℕ, C⁻¹ ≤ r⁻¹ ^ k / (k ! : ℝ) := fun k => by
    rw [inv_pow, div_eq_mul_inv, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
    linarith [hk k]
  have h0 := ge_of_tendsto' (FloorSemiring.tendsto_pow_div_factorial_atTop r⁻¹) hev
  linarith [inv_pos.2 (lt_of_lt_of_le one_pos hC)]

/-! Products and sums of series with a Cauchy bound have a Cauchy bound. -/

example {n : ℕ} {Φ Ψ : MvPowerSeries (Fin n) ℂ} (hΦ : HasCauchyBound Φ)
    (hΨ : HasCauchyBound Ψ) : HasCauchyBound (Φ * Ψ + Φ) :=
  (hΦ.mul hΨ).add hΦ

/-! Taylor series of functions analytic at the origin have a Cauchy bound. -/

example {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) : HasCauchyBound (taylorSeries f) :=
  hasCauchyBound_taylorSeries hf

end MathlibExtTest.SeveralComplexVariables
