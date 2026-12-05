/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.GouyChapman
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The printed Gouy–Chapman branch for positive charge

For a `1:1` electrolyte with `e, ε, k_B, T, C₀ > 0` and surface charge density `σ > 0`, with
`h = 4π ℓ_B σ λ_D / e` and `a = x₀ / λ_D > 0`, the reduced-charge formula `h / (2 + √(4 + h²))`
equals the printed expression `-a + √(1 + a²)`, which lies in `(0, 1)`. This is a sign and
normalization calculation, not a proof of the differential equation for the potential.

## References

* A. Tokmakoff, *Concepts in Biophysical Chemistry* (open textbook, University of Chicago,
  LibreTexts), Section 6.7 (the derivation stated here). The printed expression for `g` comes
  from this section.
-/

namespace Domains.Biology.Biophysics.GouyChapmanGEqPrintedOfPos
open WantedExt.Biology.Biophysics.GouyChapmanWanted

open Set

/-- **The printed branch for positive charge** (Tokmakoff, Section 6.7): for `e, ε, k_B, T, C₀ > 0`
and `σ > 0`, with `h = 4π ℓ_B σ λ_D / e` and `a = x₀ / λ_D > 0`,
`h / (2 + √(4 + h²)) = -a + √(1 + a²)`, and this value lies in `(0, 1)`.

Source: Tokmakoff, Section 6.7. -/
public theorem g_eq_printed_of_pos (e ε kB T C₀ σ : ℝ) (he : 0 < e) (hε : 0 < ε)
    (hkB : 0 < kB) (hT : 0 < T) (hC : 0 < C₀) (hσ : 0 < σ) :
    reducedCharge e ε kB T C₀ σ / (2 + Real.sqrt (4 + reducedCharge e ε kB T C₀ σ ^ 2)) =
        -chargeRatio e ε kB T C₀ σ + Real.sqrt (1 + chargeRatio e ε kB T C₀ σ ^ 2) ∧
      -chargeRatio e ε kB T C₀ σ + Real.sqrt (1 + chargeRatio e ε kB T C₀ σ ^ 2) ∈ Ioo 0 1 := by
  set h := reducedCharge e ε kB T C₀ σ
  set a := chargeRatio e ε kB T C₀ σ
  have hha : h * a = 2 := reducedCharge_mul_chargeRatio e ε kB T C₀ σ he hε hkB hT hC hσ.ne'
  have hh : 0 < h := by
    rw [show h = σ / Real.sqrt (2 * (ε * kB * T) * C₀) from
      reducedCharge_eq_div_sqrt e ε kB T C₀ σ he hε hkB hT hC]
    exact div_pos hσ (by positivity)
  have ha : 0 < a := pos_of_mul_pos_right (hha.symm ▸ (by norm_num : (0 : ℝ) < 2)) hh.le
  have h_eq : h = 2 / a := (eq_div_iff ha.ne').2 hha
  set s := Real.sqrt (1 + a ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have ha_lt : a < s := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hs_lt : s < 1 + a := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  have hs_eq : Real.sqrt (4 + h ^ 2) = 2 * s / a := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [h_eq, div_pow, div_pow, mul_pow, hs_sq]
    field_simp [ha.ne']
    ring
  refine ⟨?_, ⟨by linarith, by linarith⟩⟩
  apply (div_eq_iff (by positivity)).2
  rw [hs_eq, h_eq]
  field_simp [ha.ne']
  nlinarith [hs_sq]

end Domains.Biology.Biophysics.GouyChapmanGEqPrintedOfPos
