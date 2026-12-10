/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Norming elements for the integral pairing

For finite $p$, a scalar function in $L^p$ attains its norm against a function in the
conjugate unit ball. No assumption on the measure is needed, including at $p=1$.

## Reference

Sheldon Axler, *Measure, Integration & Real Analysis*, §§7A–7B, results 7.12 and 7.25.
-/

public section

namespace MeasureTheory

open Filter Set ENNReal
open scoped ENNReal

variable {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜] {μ : Measure X}
variable {p q : ℝ≥0∞} [p.HolderConjugate q]

private theorem norm_integral_pairing_le {f h : X → 𝕜} (hf : MemLp f p μ) (hh : MemLp h q μ) :
    ‖∫ x, f x * h x ∂μ‖ ≤ lpNorm f p μ * lpNorm h q μ := by
  calc
    ‖∫ x, f x * h x ∂μ‖ ≤ ∫ x, ‖f x * h x‖ ∂μ := norm_integral_le_integral_norm _
    _ = lpNorm (f * h) 1 μ :=
      (lpNorm_one_eq_integral_norm (hf.fun_mul (r := 1) hh).aestronglyMeasurable).symm
    _ ≤ _ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hh.eLpNorm_ne_top)
        (eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hh.aestronglyMeasurable)

private theorem normalized_pairing {g : X → 𝕜} (hg : MemLp g p μ) (hp : p ≠ ∞)
    (hN : lpNorm g p μ = 1) :
    ∃ h : X → 𝕜, MemLp h q μ ∧ lpNorm h q μ ≤ 1 ∧ (∫ x, g x * h x ∂μ) = 1 := by
  have hp₀ := HolderConjugate.ne_zero p q
  have hpR := ENNReal.toReal_pos hp₀ hp
  have hG : eLpNorm g p μ = 1 := by rw [← ofReal_lpNorm hg, hN, ENNReal.ofReal_one]
  let h := fun x ↦ ((‖g x‖ ^ p.toReal : ℝ) : 𝕜) / g x
  have hgm := hg.aestronglyMeasurable
  have hm : AEStronglyMeasurable h μ := by
    exact AEStronglyMeasurable.div₀ (f := fun x ↦ ((‖g x‖ ^ p.toReal : ℝ) : 𝕜))
      (RCLike.continuous_ofReal.comp_aestronglyMeasurable (by fun_prop)) hgm
  have hbound (x : X) : ‖h x‖ ≤ ‖g x‖ ^ (p.toReal - 1) := by
    by_cases hx : g x = 0
    · simp only [h, hx, _root_.div_zero, norm_zero]; exact Real.rpow_nonneg (by norm_num) _
    · rw [Real.rpow_sub_one (norm_ne_zero_iff.mpr hx), norm_div, RCLike.norm_ofReal,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hunit : eLpNorm h q μ ≤ 1 := by
    by_cases hq : q = ∞
    · have hp₁ := (HolderConjugate.eq_top_iff_eq_one q p).mp hq
      rw [hq, eLpNorm_exponent_top hm]
      simpa using eLpNormEssSup_le_of_ae_bound (μ := μ) (C := 1)
        (.of_forall fun x ↦ by simpa [hp₁] using hbound x)
    · have hp₁ := (HolderConjugate.lt_top_iff_one_lt q p).mp (lt_top_iff_ne_top.mpr hq)
      have hd : 0 < p.toReal - 1 := sub_pos.mpr (by
        simpa using (ENNReal.toReal_lt_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞) hp).mpr hp₁)
      have hexp : q * ENNReal.ofReal (p.toReal - 1) = p := by
        rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_toReal hp, ENNReal.ofReal_one]
        have he : p - 1 = q⁻¹ * p := by
          rw [← HolderConjugate.sub_one_mul_inv p q hp, mul_assoc, ENNReal.inv_mul_cancel hp₀ hp,
            mul_one]
        rw [he, ← mul_assoc, ENNReal.mul_inv_cancel (HolderConjugate.ne_zero q p) hq, one_mul]
      calc
        eLpNorm h q μ ≤ eLpNorm (fun x ↦ ‖g x‖ ^ (p.toReal - 1)) q μ := eLpNorm_mono_real hm hbound
        _ = 1 := by rw [eLpNorm_norm_rpow g hgm hd, hexp, hG, ENNReal.one_rpow]
  refine ⟨h, hunit.trans_lt (by simp), ?_, ?_⟩
  · simpa [lpNorm] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hunit
  · have hprod (x : X) : g x * h x = ((‖g x‖ ^ p.toReal : ℝ) : 𝕜) := by
      by_cases hx : g x = 0
      · simp [hx, Real.zero_rpow hpR.ne']
      · dsimp only [h]; field_simp
    have hmass : (∫ x, ‖g x‖ ^ p.toReal ∂μ) = 1 := by
      rw [lpNorm_eq_integral_norm_rpow_toReal hp₀ hp hgm] at hN
      have hnonneg : 0 ≤ ∫ x, ‖g x‖ ^ p.toReal ∂μ :=
        integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (g x)) _
      simpa [Real.rpow_inv_rpow hnonneg hpR.ne'] using congrArg (fun t : ℝ ↦ t ^ p.toReal) hN
    simp_rw [hprod, integral_ofReal, hmass, RCLike.ofReal_one]

/-- **An integral pairing that attains the norm.** On any measure space let $1\le p<\infty$,
let $q$ be its conjugate exponent, and let $f$ belong to real or complex $L^p$. There is an
$h\in L^q$ of norm at most one such that $\int fh\,d\mu=\|f\|_p$, as a nonnegative scalar.
At $p=1$ the test function belongs to $L^\infty$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §7A, proof of result
7.12, p. 198, https://measure.axler.net/. Axler uses measurable scalar functions. The
formulation for functions equal almost everywhere to measurable representatives is derived here;
replacing representatives does not change the norms or the product integral. -/
theorem MemLp.exists_integral_mul_eq_lpNorm {f : X → 𝕜} (hf : MemLp f p μ) (hp : p ≠ ∞) :
    ∃ h : X → 𝕜, MemLp h q μ ∧ lpNorm h q μ ≤ 1 ∧
      (∫ x, f x * h x ∂μ) = (lpNorm f p μ : 𝕜) := by
  by_cases hz : lpNorm f p μ = 0
  · exact ⟨0, MemLp.zero, by simp, by simp [hz]⟩
  let n := lpNorm f p μ
  have hn : 0 < n := lt_of_le_of_ne lpNorm_nonneg (Ne.symm hz)
  let g : X → 𝕜 := n⁻¹ • f
  have hg : MemLp g p μ := hf.const_smul _
  have hN : lpNorm g p μ = 1 := by
    change lpNorm (n⁻¹ • f) p μ = 1
    rw [lpNorm_const_smul]; change ‖n⁻¹‖ * n = 1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  obtain ⟨h, hh, hle, hhg⟩ := normalized_pairing (q := q) hg hp hN
  refine ⟨h, hh, hle, ?_⟩
  have heq (x : X) : f x * h x = n • (g x * h x) := by
    simp [g, smul_smul, hn.ne']
  simp_rw [heq, integral_smul, hhg, RCLike.real_smul_eq_coe_mul, mul_one]
  rfl

/-- **Dual unit-ball formula for the scalar $L^p$ norm.** For real or complex $f\in L^p(\mu)$
on any measure space, with $1\le p<\infty$ and $1/p+1/q=1$ (using $1/\infty=0$), the
supremum of $|\int fh\,d\mu|$ over all $h\in L^q(\mu)$ of norm at most one is $\|f\|_p$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §7A, result 7.12,
p. 198, https://measure.axler.net/. Axler uses measurable scalar functions. The formulation
for functions equal almost everywhere to measurable
representatives is derived here; replacing representatives does not change the norms or the
product integral. -/
theorem MemLp.lpNorm_eq_sSup_integral_mul {f : X → 𝕜} (hf : MemLp f p μ) (hp : p ≠ ∞) :
    lpNorm f p μ = sSup {r : ℝ | ∃ h : X → 𝕜, MemLp h q μ ∧ lpNorm h q μ ≤ 1 ∧
      ‖∫ x, f x * h x ∂μ‖ = r} := by
  symm
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨h, hh, hle, hfh⟩ := hf.exists_integral_mul_eq_lpNorm (q := q) hp
    exact ⟨h, hh, hle, by simp [hfh, abs_of_nonneg lpNorm_nonneg]⟩
  · rintro r ⟨h, hh, hle, rfl⟩
    exact (norm_integral_pairing_le hf hh).trans (mul_le_of_le_one_right lpNorm_nonneg hle)

/-- **Isometric embedding by integration of scalar products.** For any positive measure $\mu$
let $1<q\le\infty$ and let $p$ be its conjugate exponent. The linear map sending
$f\in L^p(\mu)$ to the functional $h\mapsto\int fh\,d\mu$ on $L^q(\mu)$ preserves
distances, over either the real or the complex scalars.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §7B, result 7.25,
p. 206, https://measure.axler.net/ (with the exponents interchanged). -/
theorem Lp.isometry_mul_lpPairing [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) :
    Isometry ((ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ p q) := by
  let B := ContinuousLinearMap.mul 𝕜 𝕜
  apply (AddMonoidHomClass.isometry_iff_norm _).mpr
  intro f
  have hpair (g : Lp 𝕜 q μ) : B.lpPairing μ p q f g = ∫ x, f x * g x ∂μ :=
    B.lpPairing_eq_integral f g
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro g
    rw [hpair]
    exact norm_integral_pairing_le (Lp.memLp f) (Lp.memLp g)
  · obtain ⟨h, hh, hle, heq⟩ := (Lp.memLp f).exists_integral_mul_eq_lpNorm (q := q) hp
    let g := hh.toLp h
    have hfh : (∫ x, f x * g x ∂μ) = ∫ x, f x * h x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hh.coeFn_toLp] with x hx using congrArg (f x * ·) hx
    have hg : ‖g‖ ≤ 1 := by simpa only [g, Lp.norm_toLp, toReal_eLpNorm] using hle
    calc
      ‖f‖ = ‖B.lpPairing μ p q f g‖ := by
        rw [hpair, hfh, heq, RCLike.norm_ofReal, abs_of_nonneg lpNorm_nonneg]; rfl
      _ ≤ ‖B.lpPairing μ p q f‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖B.lpPairing μ p q f‖ := mul_le_of_le_one_right (norm_nonneg _) hg

end MeasureTheory
