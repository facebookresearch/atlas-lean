/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.LConvolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Young's inequality for convolutions

Let $G$ be an abelian group with measurable addition and negation. Let $\mu$ be an s-finite
measure on $G$ invariant under translations and negation. Take a.e.-measurable functions
$F,H:G\to[0,\infty]$ and finite real $p,q,r\ge1$ with $\frac1p+\frac1q=1+\frac1r$.
For fixed $x$ write
$F(y)H(x-y)=\bigl(F(y)^pH(x-y)^q\bigr)^{1/r}\,F(y)^{p(1/p-1/r)}\,H(x-y)^{q(1/q-1/r)}$ and apply
Hölder's inequality with the three weights $1/r$, $1/p-1/r$, $1/q-1/r$, which are nonnegative
and sum to $1$. Raising to the power $r$, integrating in $x$ and using Tonelli's theorem with the
invariance of the measure gives $\|F*H\|_r\le\|F\|_p\|H\|_q$.
For a.e. strongly measurable real functions $f,g$, the absolute value of their convolution at $x$
is bounded by the lower integral of $|f(y)|\,|g(x-y)|$ in $y$. Applying the nonnegative estimate
to the absolute values gives the real-valued inequality.
-/

public section

open MeasureTheory
open scoped ENNReal Convolution

namespace YoungConvolution

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- **Young's inequality for convolutions of nonnegative functions.** Let $\mu$ be an
s-finite, translation- and reflection-invariant measure on an abelian group with measurable
addition and negation, and let
$p,q,r\ge1$ be real with $\frac1p+\frac1q=1+\frac1r$. For a.e.-measurable
$F,H\colon G\to[0,\infty]$,
$\Bigl(\int\bigl(\int F(y)H(x-y)\,d\mu(y)\bigr)^r d\mu(x)\Bigr)^{1/r}
\le\Bigl(\int F^p\,d\mu\Bigr)^{1/p}\Bigl(\int H^q\,d\mu\Bigr)^{1/q}$.

Source: proved here. -/
theorem lintegral_convolution_rpow_le {F H : G → ℝ≥0∞} (hF : AEMeasurable F μ)
    (hH : AEMeasurable H μ) {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) :
    (∫⁻ x, (F ⋆ₗ[μ] H) x ^ r ∂μ) ^ (1 / r) ≤
      (∫⁻ y, F y ^ p ∂μ) ^ (1 / p) * (∫⁻ y, H y ^ q ∂μ) ^ (1 / q) := by
  simp only [lconvolution_def, ← sub_eq_neg_add]
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hb : 0 ≤ 1 / p - 1 / r := by
    have : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq
    linarith
  have hc : 0 ≤ 1 / q - 1 / r := by
    have : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
    linarith
  have hpqr' : p⁻¹ + q⁻¹ = 1 + r⁻¹ := by simpa only [one_div] using hpqr
  have hb' : r⁻¹ ≤ p⁻¹ := by simpa only [one_div, sub_nonneg] using hb
  have hc' : r⁻¹ ≤ q⁻¹ := by simpa only [one_div, sub_nonneg] using hc
  set A := ∫⁻ y, F y ^ p ∂μ
  set B := ∫⁻ y, H y ^ q ∂μ
  have hHsub : AEMeasurable (fun z : G × G ↦ H (z.1 - z.2)) (μ.prod μ) :=
    hH.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant μ μ)
  -- pointwise Hölder with three exponents
  have hpt : ∀ x, (∫⁻ y, F y * H (x - y) ∂μ) ^ r ≤
      (∫⁻ y, F y ^ p * H (x - y) ^ q ∂μ) * (A ^ (r * (1 / p - 1 / r)) *
        B ^ (r * (1 / q - 1 / r))) := by
    intro x
    have hHx : AEMeasurable (fun y ↦ H (x - y)) μ :=
      hH.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
    let f : Fin 3 → G → ℝ≥0∞ :=
      ![fun y ↦ F y ^ p * H (x - y) ^ q, fun y ↦ F y ^ p, fun y ↦ H (x - y) ^ q]
    let w : Fin 3 → ℝ := ![1 / r, 1 / p - 1 / r, 1 / q - 1 / r]
    have hw : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; linarith [hpqr']
    have hw0 : ∀ i ∈ Finset.univ, 0 ≤ w i := by
      intro i _
      fin_cases i
      · change 0 ≤ 1 / r; positivity
      · change 0 ≤ 1 / p - 1 / r; exact hb
      · change 0 ≤ 1 / q - 1 / r; exact hc
    have hfm : ∀ i ∈ Finset.univ, AEMeasurable (f i) μ := by
      intro i _
      fin_cases i
      · exact (hF.pow_const p).mul (hHx.pow_const q)
      · exact hF.pow_const p
      · exact hHx.pow_const q
    have hH := ENNReal.lintegral_prod_norm_pow_le Finset.univ hfm hw hw0
    have heq : ∀ y, ∏ i, f i y ^ w i = F y * H (x - y) := by
      intro y
      simp only [Fin.prod_univ_three, f, w, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      calc F y ^ (p * (1 / r)) * H (x - y) ^ (q * (1 / r)) * F y ^ (p * (1 / p - 1 / r)) *
            H (x - y) ^ (q * (1 / q - 1 / r))
          = (F y ^ (p * (1 / r)) * F y ^ (p * (1 / p - 1 / r))) *
            (H (x - y) ^ (q * (1 / r)) * H (x - y) ^ (q * (1 / q - 1 / r))) := by ring
        _ = F y ^ (p * (1 / r) + p * (1 / p - 1 / r)) *
            H (x - y) ^ (q * (1 / r) + q * (1 / q - 1 / r)) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
            ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
        _ = F y * H (x - y) := by
          rw [show p * (1 / r) + p * (1 / p - 1 / r) = 1 by field_simp; ring,
            show q * (1 / r) + q * (1 / q - 1 / r) = 1 by field_simp; ring,
            ENNReal.rpow_one, ENNReal.rpow_one]
    simp_rw [heq] at hH
    have hBx : ∫⁻ y, H (x - y) ^ q ∂μ = B :=
      lintegral_sub_left_eq_self (fun y ↦ H y ^ q) x
    simp only [Fin.prod_univ_three, f, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hBx] at hH
    calc (∫⁻ y, F y * H (x - y) ∂μ) ^ r
        ≤ ((∫⁻ y, F y ^ p * H (x - y) ^ q ∂μ) ^ (1 / r) * A ^ (1 / p - 1 / r) *
            B ^ (1 / q - 1 / r)) ^ r := ENNReal.rpow_le_rpow hH hr0.le
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show 1 / r * r = 1 by field_simp, ENNReal.rpow_one, mul_comm (1 / p - 1 / r),
          mul_comm (1 / q - 1 / r), mul_assoc]
  -- integrate in `x`
  have hswap : ∫⁻ x, ∫⁻ y, F y ^ p * H (x - y) ^ q ∂μ ∂μ = A * B := by
    have hm := (measurePreserving_prod_neg_add_swap μ μ).lintegral_comp'
      ((hF.pow_const p).comp_fst.mul ((hH.pow_const q).comp_snd))
    rw [lintegral_lintegral (((hF.pow_const p).comp_snd).mul (hHsub.pow_const q))]
    simpa only [sub_eq_neg_add, Pi.mul_apply, A, B] using
      hm.trans (lintegral_prod_mul (hF.pow_const p) (hH.pow_const q))
  have hint : ∫⁻ x, (∫⁻ y, F y * H (x - y) ∂μ) ^ r ∂μ ≤
      A * B * (A ^ (r * (1 / p - 1 / r)) * B ^ (r * (1 / q - 1 / r))) := by
    calc ∫⁻ x, (∫⁻ y, F y * H (x - y) ∂μ) ^ r ∂μ
        ≤ ∫⁻ x, (∫⁻ y, F y ^ p * H (x - y) ^ q ∂μ) * (A ^ (r * (1 / p - 1 / r)) *
            B ^ (r * (1 / q - 1 / r))) ∂μ := lintegral_mono hpt
      _ = _ := by
        rw [lintegral_mul_const'' _ ?_, hswap]
        exact (((hF.pow_const p).comp_snd).mul (hHsub.pow_const q)).lintegral_prod_right'
  calc (∫⁻ x, (∫⁻ y, F y * H (x - y) ∂μ) ^ r ∂μ) ^ (1 / r)
      ≤ (A * B * (A ^ (r * (1 / p - 1 / r)) * B ^ (r * (1 / q - 1 / r)))) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = A ^ (1 / p) * B ^ (1 / q) := by
      have e1 : A * A ^ (r * (1 / p - 1 / r)) = A ^ (r * (1 / p)) := by
        nth_rewrite 1 [← ENNReal.rpow_one A]
        rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity)]
        congr 1; field_simp; ring
      have e2 : B * B ^ (r * (1 / q - 1 / r)) = B ^ (r * (1 / q)) := by
        nth_rewrite 1 [← ENNReal.rpow_one B]
        rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity)]
        congr 1; field_simp; ring
      rw [show A * B * (A ^ (r * (1 / p - 1 / r)) * B ^ (r * (1 / q - 1 / r))) =
          (A * A ^ (r * (1 / p - 1 / r))) * (B * B ^ (r * (1 / q - 1 / r))) by ring, e1, e2,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 2 <;> field_simp

/-- **Young's inequality for convolutions.** Let $\mu$ be an s-finite, translation- and
reflection-invariant measure on an abelian group with measurable addition and negation, and
let $p,q,r\ge1$ be real with
$\frac1p+\frac1q=1+\frac1r$. For a.e. strongly measurable real functions $f,g$,
$\|f*g\|_{L^r}\le\|f\|_{L^p}\,\|g\|_{L^q}$, where $(f*g)(x)$ is the Bochner integral
$\int f(y)g(x-y)\,d\mu(y)$. At a point $x$ where $y\mapsto f(y)g(x-y)$ is not integrable with
respect to $\mu$, the convolution is taken to be zero.

Source: proved here. See also R. F. Bass, *Real Analysis for Graduate Students*, v5.0, Exercise
23.4, p. 343. -/
theorem eLpNorm_convolution_le {f g : G → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) :
    eLpNorm (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) (ENNReal.ofReal r) μ ≤
      eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal q) μ := by
  have hconv : AEStronglyMeasurable (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) μ :=
    hf.convolution _ hg
  have ofReal_ne (t : ℝ) (ht : 1 ≤ t) : ENNReal.ofReal t ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ofReal_ne r hr) ENNReal.ofReal_ne_top hconv,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ofReal_ne p hp) ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ofReal_ne q hq) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)]
  have hpt : ∀ x, ‖(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x‖ₑ ≤
      ∫⁻ y, ‖f y‖ₑ * ‖g (x - y)‖ₑ ∂μ := by
    intro x
    rw [convolution_def]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    congr 1; ext y
    simp
  calc (∫⁻ x, ‖(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x‖ₑ ^ r ∂μ) ^ (1 / r)
      ≤ (∫⁻ x, (∫⁻ y, ‖f y‖ₑ * ‖g (x - y)‖ₑ ∂μ) ^ r ∂μ) ^ (1 / r) := by
        gcongr with x
        exact hpt x
    _ ≤ _ := by simpa only [lconvolution_def, sub_eq_neg_add] using
        lintegral_convolution_rpow_le hf.eNorm hg.eNorm hp hq hr hpqr

end YoungConvolution
