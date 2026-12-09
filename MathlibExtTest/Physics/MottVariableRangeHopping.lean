/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.MottVariableRangeHopping
import Mathlib.Tactic.NormNum

/-!
# Tests for Mott's three-dimensional variable-range hopping law

`MathlibExtTest.Physics.MottVariableRangeHopping.sample` extracts the characteristic
temperature, fourth-power radius scaling, comparison with a positive candidate radius,
and conductance identity at positive material parameters and temperature.

The examples exercise both positive and negative nonzero conductance scales.

## Main results

- `MathlibExtTest.Physics.MottVariableRangeHopping.sample`: the concrete comparison,
  characteristic-temperature relation, radius scaling, and conductance identity.

## References

P. A. Lee, *8.512 Theory of Solids II*, MIT OpenCourseWare (Spring 2009), Lecture 8,
"Mott's Variable Range Hopping", pp. 1–2, Eqs. (5)–(9),
https://ocw.mit.edu/courses/8-512-theory-of-solids-ii-spring-2009/9466f80d96d2a7c69af5e72b69d78539_MIT8_512s09_lec08.pdf.
For experimental background, see Skorupskii et al. (2022), https://doi.org/10.1111/nyas.14906,
and Xie et al. (2020), §3.2.1.1, https://doi.org/10.1021/acs.chemrev.9b00766.
-/

namespace MathlibExtTest.Physics.MottVariableRangeHopping

private lemma sample (Gstar : ℝ) :
    let hop : ℝ → ℝ := fun R =>
      Real.exp (-2 * R / 2) * Real.exp (-(3 / (4 * Real.pi * R ^ 3 * 3)) / (5 * 11))
    ∃ cR cT T₀ r : ℝ, 0 < cR ∧ 0 < cT ∧ 0 < T₀ ∧ 0 < r ∧
      5 * T₀ = cT / 24 ∧ hop 1 ≤ hop r ∧
      r ^ 4 = cR ^ 4 * (2 / 165) ∧
      Gstar * hop r = Gstar * Real.exp (-((T₀ / 11) ^ (1 / 4 : ℝ))) := by
  intro hop
  obtain ⟨cR, cT, hcR, hcT, hall⟩ := MathlibExt.Physics.mott_variable_range_hopping
  obtain ⟨T₀, hT₀, hchar, htemps⟩ := hall 2 3 5 Gstar (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨r, hr, hmax, hrad, hconductance⟩ := htemps 11 (by norm_num)
  refine ⟨cR, cT, T₀, r, hcR, hcT, hT₀, hr, ?_, ?_, ?_, hconductance⟩
  · have hden : (3 : ℝ) * 2 ^ 3 = 24 := by norm_num
    simpa only [hden] using hchar
  · exact (isMaxOn_iff.mp hmax) 1 (by norm_num)
  · norm_num at hrad
    rw [hrad, mul_pow]
    congr 1
    simpa only [Nat.cast_ofNat, one_div] using
      (Real.rpow_inv_natCast_pow (x := (2 : ℝ) / 165) (by norm_num)
        (by norm_num : (4 : ℕ) ≠ 0))

example :
    let hop : ℝ → ℝ := fun R =>
      Real.exp (-2 * R / 2) * Real.exp (-(3 / (4 * Real.pi * R ^ 3 * 3)) / (5 * 11))
    ∃ cR cT T₀ r : ℝ, 0 < cR ∧ 0 < cT ∧ 0 < T₀ ∧ 0 < r ∧
      5 * T₀ = cT / 24 ∧ hop 1 ≤ hop r ∧
      r ^ 4 = cR ^ 4 * (2 / 165) ∧
      7 * hop r = 7 * Real.exp (-((T₀ / 11) ^ (1 / 4 : ℝ))) :=
  sample 7

example :
    let hop : ℝ → ℝ := fun R =>
      Real.exp (-2 * R / 2) * Real.exp (-(3 / (4 * Real.pi * R ^ 3 * 3)) / (5 * 11))
    ∃ cR cT T₀ r : ℝ, 0 < cR ∧ 0 < cT ∧ 0 < T₀ ∧ 0 < r ∧
      5 * T₀ = cT / 24 ∧ hop 1 ≤ hop r ∧
      r ^ 4 = cR ^ 4 * (2 / 165) ∧
      (-7) * hop r = (-7) * Real.exp (-((T₀ / 11) ^ (1 / 4 : ℝ))) :=
  sample (-7)

end MathlibExtTest.Physics.MottVariableRangeHopping
