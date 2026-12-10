/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Power estimates for sums in scalar and vector-valued $L^p$

Taking the $p$-th power before estimating the size of a sum yields a bound for every positive
finite exponent. The multiplicative factor can be reduced to one below exponent one. When
the summands have disjoint supports up to a null set, the $p$-th powers add exactly.

## Reference

Sheldon Axler, *Measure, Integration & Real Analysis*, §7A, result 7.5(a), and §7B, exercise 6.
-/

public section

namespace MeasureTheory

open scoped ENNReal NNReal

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
variable {p : ℝ≥0} {f g : X → E}

/-- **A two-term power bound at every positive finite exponent.** On a measure space take two
almost everywhere strongly measurable functions $f,g$ into a normed abelian group. For
$0<p<\infty$, their extended $L^p$ sizes satisfy
$\|f+g\|_p^p\le 2^{\max(p-1,0)}(\|f\|_p^p+\|g\|_p^p)$, allowing infinite integrals.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §7A, result 7.5(a),
p. 195, and §7B, exercise 6, p. 208, https://measure.axler.net/. The book gives the factor
$2^p$ for scalar $L^p$ functions and asks for the factor one for measurable scalar functions
when $0<p<1$; the displayed bound for group-valued functions is derived here. -/
theorem eLpNorm_add_rpow_le_two_rpow_max (hp : p ≠ 0) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f + g) p μ ^ (p : ℝ) ≤
      (2 : ℝ≥0∞) ^ max ((p : ℝ) - 1) 0 * (eLpNorm f p μ ^ (p : ℝ) + eLpNorm g p μ ^ (p : ℝ)) := by
  rw [eLpNorm_nnreal_pow_eq_lintegral hp (hf.add hg), eLpNorm_nnreal_pow_eq_lintegral hp hf,
    eLpNorm_nnreal_pow_eq_lintegral hp hg, ← lintegral_add_left' (hf.eNorm.pow_const _) _,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro x
  apply (ENNReal.rpow_le_rpow (eNorm_add_le (f x) (g x)) p.coe_nonneg).trans
  rcases le_total (p : ℝ) 1 with h | h
  · simpa [max_eq_right (sub_nonpos.mpr h)] using
      ENNReal.rpow_add_le_add_rpow ‖f x‖ₑ ‖g x‖ₑ p.coe_nonneg h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ h

/-- **The elementary $p$-power sum estimate.** If $0<p<\infty$ and $f,g$ belong to $L^p$ of
an arbitrary measure with values in a normed abelian group, then
$\|f+g\|_p^p\le 2^p(\|f\|_p^p+\|g\|_p^p)$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §7A, result 7.5(a),
p. 195, https://measure.axler.net/. The book proves the real and complex measurable cases;
the group-valued, almost everywhere strongly measurable form is derived here. -/
theorem MemLp.lpNorm_add_rpow_le_two_rpow (hp : p ≠ 0) (hf : MemLp f p μ) (hg : MemLp g p μ) :
    lpNorm (f + g) p μ ^ (p : ℝ) ≤
      (2 : ℝ) ^ (p : ℝ) * (lpNorm f p μ ^ (p : ℝ) + lpNorm g p μ ^ (p : ℝ)) := by
  have h := eLpNorm_add_rpow_le_two_rpow_max hp hf.aestronglyMeasurable hg.aestronglyMeasurable
  have hb : (2 : ℝ≥0∞) ^ max ((p : ℝ) - 1) 0 ≤ 2 ^ (p : ℝ) :=
    ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (max_le (by linarith) p.coe_nonneg)
  have h' := h.trans (mul_le_mul_left hb _)
  have hfin : (2 : ℝ≥0∞) ^ (p : ℝ) * (eLpNorm f p μ ^ (p : ℝ) + eLpNorm g p μ ^ (p : ℝ)) ≠ ∞ := by
    finiteness [hf.eLpNorm_lt_top, hg.eLpNorm_lt_top]
  have htwo : ((2 : ℝ≥0∞) ^ (p : ℝ)).toReal = (2 : ℝ) ^ (p : ℝ) := by
    rw [← ENNReal.toReal_rpow]; norm_num
  simpa [lpNorm, ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_add, htwo,
    ENNReal.rpow_ne_top_of_nonneg p.coe_nonneg hf.eLpNorm_ne_top,
    ENNReal.rpow_ne_top_of_nonneg p.coe_nonneg hg.eLpNorm_ne_top] using ENNReal.toReal_mono hfin h'

/-- **Power additivity for functions supported on disjoint sets.** Let $0<p<\infty$ and
let $f,g$ be almost everywhere strongly measurable functions into a normed abelian group.
If almost everywhere at least one of $f,g$ is zero, then
$\|f+g\|_p^p=\|f\|_p^p+\|g\|_p^p$ in the extended nonnegative reals. No
integrability of the powers is assumed.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §7A, definition 7.1,
p. 194, https://measure.axler.net/. The equality is derived here from the power integral. -/
theorem eLpNorm_add_rpow_eq_of_ae_disjoint (hp : p ≠ 0) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hfg : ∀ᵐ x ∂μ, f x = 0 ∨ g x = 0) :
    eLpNorm (f + g) p μ ^ (p : ℝ) = eLpNorm f p μ ^ (p : ℝ) + eLpNorm g p μ ^ (p : ℝ) := by
  rw [eLpNorm_nnreal_pow_eq_lintegral hp (hf.add hg), eLpNorm_nnreal_pow_eq_lintegral hp hf,
    eLpNorm_nnreal_pow_eq_lintegral hp hg, ← lintegral_add_left' (hf.eNorm.pow_const _) _]
  have hp' : 0 < (p : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hp
  apply lintegral_congr_ae
  filter_upwards [hfg] with x hx
  rcases hx with hx | hx <;> simp [Pi.add_apply, hx, ENNReal.zero_rpow_of_pos hp']

end MeasureTheory
