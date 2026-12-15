/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Domains.Biology.Biochemistry.HendersonHasselbalch
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Buffer capacity of one acid–base pair

For one acid–base pair of total concentration `C`, the base taken up per litre counted from the
fully protonated form is the titration curve `B(p) = C * α(p)` with deprotonated fraction
`α(p) = 1 / (1 + 10 ^ (pKa - p))`, and the buffer capacity is its slope `β(p) = dB/dp`.
Under the Henderson–Hasselbalch hypotheses `0 < Ka`, `0 < h`, `pH = -Real.logb 10 h`,
`pKa = -Real.logb 10 Ka`, `h * A = Ka * HA`, `HA + A = C` and `0 < C`, the main theorem gives
this slope at the equilibrium `pH` as
`β(pH) = ln 10 * C * (A / C) * (1 - A / C) = ln 10 * C * Ka * h / (Ka + h)^2`,
shows that `β` is largest at `pKa`, where it equals `ln 10 * C / 4`, and gives `HA = A`
when `pH = pKa`.

## Main results

* `WantedExt.Biology.BufferCapacityWanted.titrationCurve`: the titration curve `C * α(p)`.
* `WantedExt.Biology.BufferCapacityWanted.bufferCapacity`: the buffer capacity `dB/dp`.
* `WantedExt.Biology.BufferCapacityWanted.buffer_capacity_one_pair`: the closed form of `β`,
  its maximum at `pKa`, its value `ln 10 * C / 4` there, and `[HA] = [A⁻]` at `pH = pKa`.

## References

* A. Bellelli, "Blood buffers: The viewpoint of a biochemist", *Physiological Reports* 13(9)
  (2025), e70333, https://doi.org/10.14814/phy2.70333, Section 2, "The buffer capacity of blood
  in vitro", and the note to Table 1.
* P. Flowers, K. Theopold, R. Langley and W. R. Robinson, *Chemistry 2e*, OpenStax (2019),
  Section 14.6, "Buffers", subsection "Buffer Capacity",
  https://openstax.org/books/chemistry-2e/pages/14-6-buffers.
* E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews:
  Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 1, "Amino Acids and the Role of pH",
  Section III.B, "Buffers".
-/

@[expose] public section

namespace WantedExt.Biology.BufferCapacityWanted

open Domains.Biology.Biochemistry.HendersonHasselbalch

/-- Base taken up per litre, counted from the fully protonated form: `C * α(p)` where
`α(p) = 1 / (1 + 10 ^ (pKa - p))` is the deprotonated fraction. Water ions are left out. -/
noncomputable def titrationCurve (C pKa p : ℝ) : ℝ :=
  C * (1 / (1 + (10 : ℝ) ^ (pKa - p)))

/-- Buffer capacity: the slope `dB/d pH` of the titration curve. -/
noncomputable def bufferCapacity (C pKa p : ℝ) : ℝ :=
  deriv (titrationCurve C pKa) p

private theorem hasDerivAt_titrationCurve (C pKa p : ℝ) :
    HasDerivAt (titrationCurve C pKa)
      (Real.log 10 * C * (1 / (1 + (10 : ℝ) ^ (pKa - p)))
        * (1 - 1 / (1 + (10 : ℝ) ^ (pKa - p)))) p := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have hd : (1 : ℝ) + (10 : ℝ) ^ (pKa - p) ≠ 0 := by positivity
  have he : HasDerivAt (fun p : ℝ => pKa - p) (-1) p := by
    have h := (hasDerivAt_const p pKa).sub (hasDerivAt_id p)
    rw [show (0 : ℝ) - 1 = -1 by norm_num] at h
    exact h
  have hrpow : HasDerivAt (fun p : ℝ => (10 : ℝ) ^ (pKa - p))
      ((10 : ℝ) ^ (pKa - p) * Real.log 10 * -1) p :=
    (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 10) (pKa - p)).hasDerivAt.comp
      p he
  have hden : HasDerivAt (fun p : ℝ => 1 + (10 : ℝ) ^ (pKa - p))
      (0 + ((10 : ℝ) ^ (pKa - p) * Real.log 10 * -1)) p :=
    (hasDerivAt_const p 1).add hrpow
  have hdiv : HasDerivAt (fun p : ℝ => 1 / (1 + (10 : ℝ) ^ (pKa - p)))
      ((0 * (1 + (10 : ℝ) ^ (pKa - p))
        - 1 * (0 + ((10 : ℝ) ^ (pKa - p) * Real.log 10 * -1)))
        / (1 + (10 : ℝ) ^ (pKa - p)) ^ 2) p :=
    (hasDerivAt_const p 1).div hden hd
  have hmul : HasDerivAt (fun p : ℝ => C * (1 / (1 + (10 : ℝ) ^ (pKa - p))))
      (C * ((0 * (1 + (10 : ℝ) ^ (pKa - p))
        - 1 * (0 + ((10 : ℝ) ^ (pKa - p) * Real.log 10 * -1)))
        / (1 + (10 : ℝ) ^ (pKa - p)) ^ 2)) p :=
    hdiv.const_mul C
  have hval : C * ((0 * (1 + (10 : ℝ) ^ (pKa - p))
        - 1 * (0 + ((10 : ℝ) ^ (pKa - p) * Real.log 10 * -1)))
        / (1 + (10 : ℝ) ^ (pKa - p)) ^ 2)
      = Real.log 10 * C * (1 / (1 + (10 : ℝ) ^ (pKa - p)))
        * (1 - 1 / (1 + (10 : ℝ) ^ (pKa - p))) := by
    field_simp
    ring
  rw [hval] at hmul
  exact hmul

private theorem bufferCapacity_eq (C pKa p : ℝ) :
    bufferCapacity C pKa p = Real.log 10 * C * (1 / (1 + (10 : ℝ) ^ (pKa - p)))
      * (1 - 1 / (1 + (10 : ℝ) ^ (pKa - p))) := by
  unfold bufferCapacity
  rw [(hasDerivAt_titrationCurve C pKa p).deriv]

/-- **Buffer capacity of one acid–base pair** (Bellelli, *Physiol. Rep.* 13(9) (2025), e70333,
Section 2 and note to Table 1, https://doi.org/10.14814/phy2.70333; Flowers et al.,
*Chemistry 2e*, OpenStax (2019), Section 14.6,
https://openstax.org/books/chemistry-2e/pages/14-6-buffers; Abali et al.,
*LIR Biochemistry*, 9th ed. (2025), Chapter 1, Section III.B). With `C`, `Ka`, `h`,
`pH`, `pKa`, `HA`, `A` as in the Henderson–Hasselbalch equation, let
`B(p) = C / (1 + 10 ^ (pKa - p))` and `β(p) = dB/dp`. Then
`β(pH) = ln 10 * C * (A / C) * (1 - A / C) = ln 10 * C * Ka * h / (Ka + h)^2`;
`β` is largest at `pKa`, where it equals `ln 10 * C / 4`, and `pH = pKa` gives `HA = A`.
Here `ln` is `Real.log`, `log₁₀` is `Real.logb 10` and `10 ^ x` is `Real.rpow`. -/
public theorem buffer_capacity_one_pair {Ka h HA A C pH pKa : ℝ} (hKa : 0 < Ka)
    (hh : 0 < h) (hpH : pH = -Real.logb 10 h) (hpKa : pKa = -Real.logb 10 Ka)
    (heq : h * A = Ka * HA) (hC : HA + A = C) (hC₀ : 0 < C) :
    bufferCapacity C pKa pH = Real.log 10 * C * (A / C) * (1 - A / C) ∧
      bufferCapacity C pKa pH = Real.log 10 * C * Ka * h / (Ka + h) ^ 2 ∧
      (∀ p : ℝ, bufferCapacity C pKa p ≤ bufferCapacity C pKa pKa) ∧
      bufferCapacity C pKa pKa = Real.log 10 * C / 4 ∧
      (pH = pKa → HA = A) := by
  obtain ⟨-, hfrac, -, -, -, -, -, hmid⟩ :=
    henderson_hasselbalch hKa hh hpH hpKa heq hC hC₀
  have hCne : C ≠ 0 := ne_of_gt hC₀
  have hKh : Ka + h ≠ 0 := ne_of_gt (by linarith)
  have h1 : bufferCapacity C pKa pH
      = Real.log 10 * C * (A / C) * (1 - A / C) := by
    rw [bufferCapacity_eq, hfrac]
  have e1 : A / C = Ka / (Ka + h) := by
    rw [div_eq_div_iff hCne hKh]
    linear_combination heq + Ka * hC
  have e2 : 1 - Ka / (Ka + h) = h / (Ka + h) := by
    rw [eq_div_iff hKh]
    field_simp
    ring
  have hkk : (1 : ℝ) / (1 + (10 : ℝ) ^ (pKa - pKa)) = 1 / 2 := by
    rw [sub_self, Real.rpow_zero]
    norm_num
  have h4 : bufferCapacity C pKa pKa = Real.log 10 * C / 4 := by
    rw [bufferCapacity_eq, hkk]
    ring
  refine ⟨h1, ?_, ?_, h4, fun hpHpKa => hmid.2 hpHpKa⟩
  · rw [h1, e1, e2]
    field_simp
  · intro p
    rw [h4, bufferCapacity_eq]
    set α : ℝ := 1 / (1 + (10 : ℝ) ^ (pKa - p))
    have hL : 0 < Real.log 10 * C := mul_pos (Real.log_pos (by norm_num)) hC₀
    have hα : α * (1 - α) ≤ 1 / 4 := by
      have hsq := sq_nonneg (α - 1 / 2)
      linarith
    calc Real.log 10 * C * α * (1 - α)
        = (Real.log 10 * C) * (α * (1 - α)) := by ring
      _ ≤ (Real.log 10 * C) * (1 / 4) := mul_le_mul_of_nonneg_left hα hL.le
      _ = Real.log 10 * C / 4 := by ring

end WantedExt.Biology.BufferCapacityWanted
