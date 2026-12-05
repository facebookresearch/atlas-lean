/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Padé bound for the logarithm

The `(1, 1)` Padé approximant of `log x` at `x = 1` is `2 (x - 1) / (x + 1)`, and it bounds the
logarithm on either side of `1`: `2 (x - 1) / (x + 1) ≤ log x` for `x ≥ 1`, and
`log x ≤ 2 (x - 1) / (x + 1)` for `0 < x ≤ 1`.

## Main results

* `Real.two_mul_sub_one_div_add_one_le_log`: `2 (x - 1) / (x + 1) ≤ log x` for `x ≥ 1`.
* `Real.log_le_two_mul_sub_one_div_add_one`: `log x ≤ 2 (x - 1) / (x + 1)` for `0 < x ≤ 1`.

## Implementation notes

With `u = (x - 1) / (x + 1)`, `log x = 2 artanh u` (`Real.artanh_eq_half_log`), and
`u ≤ u + u³ / 3 ≤ artanh u` for `0 ≤ u < 1` (`Real.add_pow_three_div_three_le_artanh`). The bound
for `x ≤ 1` is the bound for `1 / x ≥ 1`.

## References

* F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*,
  https://dlmf.nist.gov/, Release 1.2.8 (2026-09-15), (4.37.24) `artanh z = (1 / 2) ln ((1 + z) /
  (1 - z))` and (4.38.5) the power series of `artanh`.
-/

@[expose] public section

namespace Real

/-- **Padé lower bound for the logarithm.** For every real `x ≥ 1`,
`2 (x - 1) / (x + 1) ≤ log x`.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), (4.37.24) and (4.38.5): with `u = (x - 1) / (x + 1)`,
`log x = 2 artanh u = 2 (u + u³ / 3 + ⋯) ≥ 2 u`. -/
theorem two_mul_sub_one_div_add_one_le_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ log x := by
  have hx1 : 0 < x + 1 := by linarith
  set u := (x - 1) / (x + 1) with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hx1.le
  have hu1 : u < 1 := by rw [hu, div_lt_one hx1]; linarith
  have hart := add_pow_three_div_three_le_artanh hu0 hu1
  rw [artanh_eq_half_log ⟨by linarith, hu1.le⟩] at hart
  have hq : (1 + u) / (1 - u) = x := by
    rw [hu]
    field_simp
    ring
  rw [hq] at hart
  have h3 : 0 ≤ u ^ 3 / 3 := by positivity
  have h2 : 2 * (x - 1) / (x + 1) = 2 * u := by rw [hu]; ring
  rw [h2]
  linarith

/-- **Padé upper bound for the logarithm.** For every real `x` with `0 < x ≤ 1`,
`log x ≤ 2 (x - 1) / (x + 1)`.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), (4.37.24) and (4.38.5); derived here from
`Real.two_mul_sub_one_div_add_one_le_log` applied to `1 / x`. -/
theorem log_le_two_mul_sub_one_div_add_one {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1) :
    log x ≤ 2 * (x - 1) / (x + 1) := by
  have h := two_mul_sub_one_div_add_one_le_log ((one_le_inv₀ hx0).2 hx)
  rw [log_inv] at h
  have heq : 2 * (x⁻¹ - 1) / (x⁻¹ + 1) = -(2 * (x - 1) / (x + 1)) := by
    have : x + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [heq] at h
  linarith

end Real
