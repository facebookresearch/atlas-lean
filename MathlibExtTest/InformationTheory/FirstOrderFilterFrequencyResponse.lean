/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FirstOrderFilterFrequencyResponse

import Mathlib.Tactic.NormNum

open scoped Topology
open MathlibExt.ControlTheory

namespace MathlibExtTest.InformationTheory.FirstOrderFilterFrequencyResponse

/-- At `τ = 2`, `ω = 1`, the high-pass response in `i * ω * τ` form. -/
example : firstOrderHighPass 2 = Complex.I * ((1 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) /
    (1 + Complex.I * ((1 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : firstOrderHighPass ((1 : ℝ) * 2) =
      Complex.I * ((1 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) /
        (1 + Complex.I * ((1 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) :=
    (hmain.1 1).1
  have e : (1 : ℝ) * 2 = 2 := by norm_num
  rw [e] at h
  exact h

/-- At `τ = 2`, `ω = 1`, the low-pass squared gain is `1 / 5`. -/
example : ‖firstOrderLowPass 2‖ ^ 2 = 1 / 5 := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : ‖firstOrderLowPass ((1 : ℝ) * 2)‖ ^ 2 = 1 / (1 + 1 ^ 2 * 2 ^ 2) :=
    (hmain.1 1).2.1
  have e : (1 : ℝ) * 2 = 2 := by norm_num
  rw [e] at h
  norm_num at h
  exact h

/-- At `τ = 2`, `ω = 1`, the high-pass squared gain is `4 / 5`. -/
example : ‖firstOrderHighPass 2‖ ^ 2 = 4 / 5 := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : ‖firstOrderHighPass ((1 : ℝ) * 2)‖ ^ 2 = (1 ^ 2 * 2 ^ 2) / (1 + 1 ^ 2 * 2 ^ 2) :=
    (hmain.1 1).2.2.1
  have e : (1 : ℝ) * 2 = 2 := by norm_num
  rw [e] at h
  norm_num at h
  exact h

/-- At `τ = 2`, `ω = 1`, both squared gains lie in `[0, 1]`. -/
example : ‖firstOrderLowPass 2‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 ∧
    ‖firstOrderHighPass 2‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have hl : ‖firstOrderLowPass ((1 : ℝ) * 2)‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    (hmain.1 1).2.2.2.1
  have hh : ‖firstOrderHighPass ((1 : ℝ) * 2)‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    (hmain.1 1).2.2.2.2.1
  have e : (1 : ℝ) * 2 = 2 := by norm_num
  rw [e] at hl hh
  exact ⟨hl, hh⟩

/-- At `τ = 2`, `ω = 1`, the squared gains sum to one. -/
example : ‖firstOrderLowPass 2‖ ^ 2 + ‖firstOrderHighPass 2‖ ^ 2 = 1 := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : ‖firstOrderLowPass ((1 : ℝ) * 2)‖ ^ 2 +
      ‖firstOrderHighPass ((1 : ℝ) * 2)‖ ^ 2 = 1 :=
    (hmain.1 1).2.2.2.2.2.1
  have e : (1 : ℝ) * 2 = 2 := by norm_num
  rw [e] at h
  exact h

/-- At `τ = 2`, `ω = 1`, the low-pass phase is `-arctan 2`. -/
example : Complex.arg (firstOrderLowPass 2) = -Real.arctan 2 := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : Complex.arg (firstOrderLowPass ((1 : ℝ) * 2)) = -Real.arctan ((1 : ℝ) * 2) :=
    (hmain.1 1).2.2.2.2.2.2.1
  have e : (1 : ℝ) * 2 = 2 := by norm_num
  rw [e] at h
  exact h

/-- At `τ = 2`, `ω = 1`, the low-pass phase lies in `(-π / 2, π / 2)`. -/
example : Complex.arg (firstOrderLowPass 2) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : Complex.arg (firstOrderLowPass ((1 : ℝ) * 2)) ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    (hmain.1 1).2.2.2.2.2.2.2.1
  have e : (1 : ℝ) * 2 = 2 := by norm_num
  rw [e] at h
  exact h

/-- At `τ = 2`, `ω = 1`, the low-pass phase is assigned. -/
example : (if firstOrderLowPass 2 = 0 then (none : Option ℝ)
    else some (Complex.arg (firstOrderLowPass 2))) = some (-Real.arctan 2) := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : (if firstOrderLowPass ((1 : ℝ) * 2) = 0 then (none : Option ℝ)
      else some (Complex.arg (firstOrderLowPass ((1 : ℝ) * 2)))) =
      some (-Real.arctan ((1 : ℝ) * 2)) :=
    (hmain.1 1).2.2.2.2.2.2.2.2.1
  have e : (1 : ℝ) * 2 = 2 := by norm_num
  rw [e] at h
  exact h

/-- At `τ = 2`, `ω = 1`, the high-pass phase is `arctan (1 / 2)`. -/
example : Complex.arg (firstOrderHighPass 2) = Real.arctan (1 / 2) := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h := ((hmain.1 1).2.2.2.2.2.2.2.2.2.1 (by norm_num : (1 : ℝ) ≠ 0)).1
  have e : (1 : ℝ) * 2 = 2 := by norm_num
  have h' : Complex.arg (firstOrderHighPass ((1 : ℝ) * 2)) =
      Real.arctan (1 / ((1 : ℝ) * 2)) := h
  rw [e] at h'
  exact h'

/-- At `τ = 2`, `ω = 1`, the high-pass phase is assigned. -/
example : (if firstOrderHighPass 2 = 0 then (none : Option ℝ)
    else some (Complex.arg (firstOrderHighPass 2))) = some (Real.arctan (1 / 2)) := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h := ((hmain.1 1).2.2.2.2.2.2.2.2.2.1 (by norm_num : (1 : ℝ) ≠ 0)).2
  have e : (1 : ℝ) * 2 = 2 := by norm_num
  have h' : (if firstOrderHighPass ((1 : ℝ) * 2) = 0 then (none : Option ℝ)
      else some (Complex.arg (firstOrderHighPass ((1 : ℝ) * 2)))) =
      some (Real.arctan (1 / ((1 : ℝ) * 2))) := h
  rw [e] at h'
  exact h'

/-- At `τ = 2`, `ω = 1`, the high-pass phase is positive. -/
example : 0 < Complex.arg (firstOrderHighPass 2) := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : 0 < Complex.arg (firstOrderHighPass ((1 : ℝ) * 2)) :=
    (hmain.1 1).2.2.2.2.2.2.2.2.2.2.1 (by norm_num : (0 : ℝ) < 1)
  have e : (1 : ℝ) * 2 = 2 := by norm_num
  rw [e] at h
  exact h

/-- At `τ = 2`, `ω = -1`, the high-pass phase is negative. -/
example : Complex.arg (firstOrderHighPass (-2)) < 0 := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : Complex.arg (firstOrderHighPass ((-1 : ℝ) * 2)) < 0 :=
    (hmain.1 (-1)).2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num : (-1 : ℝ) < 0)
  have e : (-1 : ℝ) * 2 = -2 := by norm_num
  rw [e] at h
  exact h

/-- At `τ = 2`, the low-pass gain is `1 / √2` at the corner `ω = 1 / 2`. -/
example : ‖firstOrderLowPass 1‖ = 1 / Real.sqrt 2 := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : ‖firstOrderLowPass (((1 : ℝ) / 2) * 2)‖ = 1 / Real.sqrt 2 ↔
      |(1 : ℝ) / 2| = 1 / 2 :=
    (hmain.1 ((1 : ℝ) / 2)).2.2.2.2.2.2.2.2.2.2.2.2.1
  have e : ((1 : ℝ) / 2) * 2 = 1 := by norm_num
  rw [e] at h
  exact h.mpr (by norm_num)

/-- At `τ = 2`, the low-pass gain is not `1 / √2` away from the corner. -/
example : ¬ ‖firstOrderLowPass 2‖ = 1 / Real.sqrt 2 := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : ‖firstOrderLowPass ((1 : ℝ) * 2)‖ = 1 / Real.sqrt 2 ↔ |(1 : ℝ)| = 1 / 2 :=
    (hmain.1 1).2.2.2.2.2.2.2.2.2.2.2.2.1
  have e : (1 : ℝ) * 2 = 2 := by norm_num
  rw [e] at h
  rw [h]
  norm_num

/-- At `τ = 2`, the high-pass gain is `1 / √2` at the corner `ω = 1 / 2`. -/
example : ‖firstOrderHighPass 1‖ = 1 / Real.sqrt 2 := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : ‖firstOrderHighPass (((1 : ℝ) / 2) * 2)‖ = 1 / Real.sqrt 2 ↔
      |(1 : ℝ) / 2| = 1 / 2 :=
    (hmain.1 ((1 : ℝ) / 2)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e : ((1 : ℝ) / 2) * 2 = 1 := by norm_num
  rw [e] at h
  exact h.mpr (by norm_num)

/-- At `τ = 2`, the high-pass gain is not `1 / √2` away from the corner. -/
example : ¬ ‖firstOrderHighPass 2‖ = 1 / Real.sqrt 2 := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : ‖firstOrderHighPass ((1 : ℝ) * 2)‖ = 1 / Real.sqrt 2 ↔ |(1 : ℝ)| = 1 / 2 :=
    (hmain.1 1).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e : (1 : ℝ) * 2 = 2 := by norm_num
  rw [e] at h
  rw [h]
  norm_num

/-- At `τ = 2`, the corner phases at `ω = 1 / 2` are `-π / 4` and `π / 4`. -/
example : Complex.arg (firstOrderLowPass 1) = -(Real.pi / 4) ∧
    Complex.arg (firstOrderHighPass 1) = Real.pi / 4 := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have hl : Complex.arg (firstOrderLowPass (((1 : ℝ) / 2) * 2)) = -(Real.pi / 4) :=
    hmain.2.2.2.2.2.2.2.1
  have hh : Complex.arg (firstOrderHighPass (((1 : ℝ) / 2) * 2)) = Real.pi / 4 :=
    hmain.2.2.2.2.2.2.2.2.1
  have e : ((1 : ℝ) / 2) * 2 = 1 := by norm_num
  rw [e] at hl hh
  exact ⟨hl, hh⟩

/-- At `τ = 2`, the corner phases at `ω = -(1 / 2)` are `π / 4` and `-π / 4`. -/
example : Complex.arg (firstOrderLowPass (-1)) = Real.pi / 4 ∧
    Complex.arg (firstOrderHighPass (-1)) = -(Real.pi / 4) := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have hl : Complex.arg (firstOrderLowPass ((-((1 : ℝ) / 2)) * 2)) = Real.pi / 4 :=
    hmain.2.2.2.2.2.2.2.2.2.1
  have hh : Complex.arg (firstOrderHighPass ((-((1 : ℝ) / 2)) * 2)) = -(Real.pi / 4) :=
    hmain.2.2.2.2.2.2.2.2.2.2.1
  have e : (-((1 : ℝ) / 2)) * 2 = -1 := by norm_num
  rw [e] at hl hh
  exact ⟨hl, hh⟩

/-- At `τ = 2`, the high-pass response vanishes at zero frequency. -/
example : firstOrderHighPass 0 = 0 := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : firstOrderHighPass ((0 : ℝ) * 2) = 0 := hmain.2.2.2.2.2.1
  have e : (0 : ℝ) * 2 = 0 := by norm_num
  rw [e] at h
  exact h

/-- At `τ = 2`, no phase is assigned to the zero high-pass response at `ω = 0`. -/
example : (if firstOrderHighPass 0 = 0 then (none : Option ℝ)
    else some (Complex.arg (firstOrderHighPass 0))) = none := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : (if firstOrderHighPass ((0 : ℝ) * 2) = 0 then (none : Option ℝ)
      else some (Complex.arg (firstOrderHighPass ((0 : ℝ) * 2)))) = none :=
    hmain.2.2.2.2.2.2.1
  have e : (0 : ℝ) * 2 = 0 := by norm_num
  rw [e] at h
  exact h

/-- At `τ = 2`, `ω = 1`, the low-pass decibel response is `-10 * logb 10 5`. -/
example : 20 * Real.logb 10 ‖firstOrderLowPass 2‖ = -10 * Real.logb 10 5 := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : 20 * Real.logb 10 ‖firstOrderLowPass ((1 : ℝ) * 2)‖ =
      -10 * Real.logb 10 (1 + 1 ^ 2 * 2 ^ 2) :=
    (hmain.1 1).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have e : (1 : ℝ) * 2 = 2 := by norm_num
  have h5 : (1 : ℝ) + 1 ^ 2 * 2 ^ 2 = 5 := by norm_num
  rw [e, h5] at h
  exact h

/-- Corollary: at `τ = 2`, `ω = 1`, the low-pass gain is `1 / √5`. -/
example : ‖firstOrderLowPass 2‖ = 1 / Real.sqrt 5 := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  have h : ‖firstOrderLowPass ((1 : ℝ) * 2)‖ ^ 2 = 1 / (1 + 1 ^ 2 * 2 ^ 2) :=
    (hmain.1 1).2.1
  have e : (1 : ℝ) * 2 = 2 := by norm_num
  rw [e] at h
  norm_num at h
  have h2 : ((1 : ℝ) / Real.sqrt 5) ^ 2 = 1 / 5 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [h, h2])

/-- At `τ = 2`, the low-pass gain tends to one at zero frequency. -/
example : Filter.Tendsto (fun ω : ℝ => ‖firstOrderLowPass (ω * 2)‖) (𝓝 0) (𝓝 1) := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  exact hmain.2.1

/-- At `τ = 2`, the high-pass gain tends to zero at zero frequency. -/
example : Filter.Tendsto (fun ω : ℝ => ‖firstOrderHighPass (ω * 2)‖) (𝓝 0) (𝓝 0) := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  exact hmain.2.2.1

/-- At `τ = 2`, the low-pass gain tends to zero as `|ω| → ∞`. -/
example : Filter.Tendsto (fun ω : ℝ => ‖firstOrderLowPass (ω * 2)‖)
    (Filter.comap (fun ω : ℝ => |ω|) Filter.atTop) (𝓝 0) := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  exact hmain.2.2.2.1

/-- At `τ = 2`, the high-pass gain tends to one as `|ω| → ∞`. -/
example : Filter.Tendsto (fun ω : ℝ => ‖firstOrderHighPass (ω * 2)‖)
    (Filter.comap (fun ω : ℝ => |ω|) Filter.atTop) (𝓝 1) := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  exact hmain.2.2.2.2.1

/-- At `τ = 2`, the low-pass decibel response tends to zero at zero frequency. -/
example : Filter.Tendsto
    (fun ω : ℝ => 20 * Real.logb 10 ‖firstOrderLowPass (ω * 2)‖) (𝓝 0) (𝓝 0) := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  exact hmain.2.2.2.2.2.2.2.2.2.2.2.1

/-- At `τ = 2`, the low-pass asymptote holds as `|ω| → ∞`. -/
example : Filter.Tendsto
    (fun ω : ℝ => 20 * Real.logb 10 ‖firstOrderLowPass (ω * 2)‖ -
      (-20 * Real.logb 10 (|ω| * 2)))
    (Filter.comap (fun ω : ℝ => |ω|) Filter.atTop) (𝓝 0) := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  exact hmain.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- At `τ = 2`, the high-pass asymptote holds near zero in a punctured neighborhood. -/
example : Filter.Tendsto
    (fun ω : ℝ => 20 * Real.logb 10 ‖firstOrderHighPass (ω * 2)‖ -
      20 * Real.logb 10 (|ω| * 2))
    (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  exact hmain.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- At `τ = 2`, the high-pass decibel response tends to zero as `|ω| → ∞`. -/
example : Filter.Tendsto
    (fun ω : ℝ => 20 * Real.logb 10 ‖firstOrderHighPass (ω * 2)‖)
    (Filter.comap (fun ω : ℝ => |ω|) Filter.atTop) (𝓝 0) := by
  have hmain := InformationTheory.firstOrderFilterFrequencyResponse (2 : ℝ) (by norm_num)
  exact hmain.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end MathlibExtTest.InformationTheory.FirstOrderFilterFrequencyResponse
