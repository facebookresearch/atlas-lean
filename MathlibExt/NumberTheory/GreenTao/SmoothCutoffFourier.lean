/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The smooth cutoff `χ` and its Fourier representation

The Goldston–Yıldırım weights in the proof of the Green–Tao theorem are built from a smooth,
compactly supported cutoff `χ`. To evaluate the resulting correlation sums one writes
`χ(log d / log R)` as a Fourier-type integral over the variable `ξ`, truncates the integral to
`|ξ| ≤ √(log R)`, and computes the resulting double integral of the Fourier transform against a
rational kernel. This file supplies these analytic inputs.

## Main definitions

* `chi`: a smooth bump function on `ℝ` with `χ = 1` on `[-1/2, 1/2]`, `0 ≤ χ ≤ 1`, and
  `χ(x) = 0` for `|x| ≥ 1`.
* `chiFourier`: the Fourier transform of the Schwartz function `x ↦ eˣ χ(x)`, so that
  `eˣ χ(x) = ∫ exp(2π i x ξ) chiFourier(ξ) dξ`.
* `cChi`: the normalizing constant `∫_0^∞ χ'(x)² dx`.

## Main results

* `chi_eq_fourier_integral`: `χ(log d / log R) = ∫ d^{-(1 - 2π i ξ)/log R} chiFourier(ξ) dξ`.
* `chiFourier_rapid_decay`: `chiFourier` decays faster than any power of `1 + |ξ|`.
* `chi_truncated_fourier_approx`: for `Real.exp 1 ≤ R` and `1 ≤ d`, the error of truncating the
  integral to `|ξ| ≤ √(log R)` is `O_A(d^{-1/log R} (log R)^{-A})`.
* `double_integral_chiFourier_eq_cChi`: the double integral of
  `(1 - 2π i ξ)(1 - 2π i ξ') / (2 - 2π i (ξ + ξ')) chiFourier(ξ) chiFourier(ξ')` equals `cChi`,
  and `double_integral_chiFourier_truncated_tendsto` gives the same limit for the integrals over
  growing squares.

## References

* T. Tao, *The Gaussian primes contain arbitrarily shaped constellations*, J. Anal. Math. 99
  (2006); and B. Green, T. Tao, *The primes contain arbitrarily long arithmetic progressions*,
  Ann. of Math. 167 (2008).
* D. Conlon, J. Fox, Y. Zhao, *The Green–Tao theorem: an exposition*, EMS Surv. Math. Sci. 1
  (2014), 257–291, arXiv:1403.2957v2, Definition 8.2 and Equations (30) and (38).
-/

namespace MathlibExt.NumberTheory.GreenTao

open MeasureTheory Set Filter
open scoped SchwartzMap FourierTransform ContDiff Topology

/-
The definitions below are public but not exposed: `chi`, `chiFourier` and `cChi` are used
through the theorems of this file, so their auxiliary constructions stay private.
-/
public section

/-- The bump function underlying `chi`: equal to `1` on the closed ball of radius `1 / 2` about
`0` and supported in the open ball of radius `1`. -/
private noncomputable def chiBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The smooth cutoff `χ` of Conlon–Fox–Zhao (2014), Definition 8.2: a smooth function on `ℝ`
with `χ(0) = 1`, `0 ≤ χ ≤ 1`, and support in `[-1, 1]`. -/
public noncomputable def chi (x : ℝ) : ℝ := chiBump x

public theorem chi_zero : chi 0 = 1 :=
  chiBump.one_of_mem_closedBall (Metric.mem_closedBall_self chiBump.rIn_pos.le)

public theorem chi_nonneg (x : ℝ) : 0 ≤ chi x := chiBump.nonneg' x

public theorem chi_le_one (x : ℝ) : chi x ≤ 1 := chiBump.le_one

public theorem chi_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : chi x = 0 :=
  chiBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx)

public theorem contDiff_chi : ContDiff ℝ (⊤ : ℕ∞) chi := chiBump.contDiff

public theorem hasCompactSupport_chi : HasCompactSupport chi := chiBump.hasCompactSupport

/-- The complex-valued function `x ↦ eˣ χ(x)`, whose Fourier transform is `chiFourier`. -/
private noncomputable def chiExp (x : ℝ) : ℂ := ((Real.exp x * chi x : ℝ) : ℂ)

private theorem contDiff_chiExp : ContDiff ℝ ∞ chiExp :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.mul contDiff_chi)

private theorem hasCompactSupport_chiExp : HasCompactSupport chiExp :=
  (hasCompactSupport_chi.mul_left (f := Real.exp)).comp_left Complex.ofReal_zero

/-- `x ↦ eˣ χ(x)` as a Schwartz function. -/
private noncomputable def chiExpSchwartz : 𝓢(ℝ, ℂ) :=
  hasCompactSupport_chiExp.toSchwartzMap contDiff_chiExp

/-- The Fourier transform of `x ↦ eˣ χ(x)`, as a Schwartz function. -/
private noncomputable def chiFourierSchwartz : 𝓢(ℝ, ℂ) := 𝓕 chiExpSchwartz

/-- The Fourier transform `ξ ↦ ∫ exp(-2π i x ξ) eˣ χ(x) dx` of `x ↦ eˣ χ(x)`. -/
public noncomputable def chiFourier (ξ : ℝ) : ℂ := chiFourierSchwartz ξ

public theorem continuous_chiFourier : Continuous chiFourier := chiFourierSchwartz.continuous

/-- `chiFourier` decays faster than any power of `1 + |ξ|`. -/
public theorem chiFourier_rapid_decay (A : ℕ) :
    ∃ C > 0, ∀ ξ : ℝ, ‖chiFourier ξ‖ ≤ C / (1 + |ξ|) ^ A := by
  have h := fun ξ : ℝ => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (A, 0))
    le_rfl le_rfl chiFourierSchwartz ξ
  set C := 2 ^ (A, 0).1 * ((Finset.Iic (A, 0)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2)
    chiFourierSchwartz
  have hC : 0 ≤ C := le_trans (by positivity) (h 0)
  refine ⟨C + 1, by linarith, fun ξ => ?_⟩
  have hξ := h ξ
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hξ
  have hpos : 0 < (1 + |ξ|) ^ A := by positivity
  rw [le_div_iff₀ hpos]
  change ‖chiFourierSchwartz ξ‖ * _ ≤ _
  rw [mul_comm]
  linarith

/-- The normalizing constant `c_χ = ∫_0^∞ χ'(x)² dx` of Conlon–Fox–Zhao (2014), Equation (38). -/
public noncomputable def cChi : ℝ := ∫ x in Set.Ioi (0 : ℝ), (deriv chi x) ^ 2

/-! ### Elementary facts about `chi` and `chiFourier` -/

private theorem differentiable_chi : Differentiable ℝ chi := contDiff_chi.differentiable (by simp)

private theorem continuous_deriv_chi : Continuous (deriv chi) :=
  contDiff_chi.continuous_deriv (by exact_mod_cast le_top)

/-- `chiFourier` is integrable. -/
public theorem integrable_chiFourier : Integrable chiFourier := chiFourierSchwartz.integrable

/-- `ξ ↦ |ξ| ^ k * ‖chiFourier ξ‖` is integrable for every `k`. -/
public theorem integrable_pow_mul_norm_chiFourier (k : ℕ) :
    Integrable (fun ξ : ℝ => |ξ| ^ k * ‖chiFourier ξ‖) := by
  have h := chiFourierSchwartz.integrable_pow_mul volume k
  simp only [Real.norm_eq_abs] at h
  exact h

/-- The frequency weight `1 - 2π i ξ`. -/
private noncomputable def zw (ξ : ℝ) : ℂ := (1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ : ℂ)

private theorem continuous_zw : Continuous zw := by
  unfold zw
  fun_prop

private theorem zw_re (ξ : ℝ) : (zw ξ).re = 1 := by simp [zw]

private theorem zw_im (ξ : ℝ) : (zw ξ).im = -(2 * Real.pi * ξ) := by simp [zw]

private theorem norm_zw_le (ξ : ℝ) : ‖zw ξ‖ ≤ 1 + 2 * Real.pi * |ξ| := by
  unfold zw
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

private theorem zw_add_ne_zero (ξ ξ' : ℝ) : zw ξ + zw ξ' ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [Complex.add_re, zw_re, Complex.zero_re] at this
  norm_num at this

private theorem norm_ek (ξ x : ℝ) : ‖Complex.exp (-(zw ξ) * (x : ℂ))‖ = Real.exp (-x) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, zw_re, zw_im]

private theorem continuous_ek_mul (x : ℝ) :
    Continuous (fun ξ : ℝ => Complex.exp (-(zw ξ) * (x : ℂ)) * chiFourier ξ) :=
  ((continuous_zw.neg.mul continuous_const).cexp).mul continuous_chiFourier

private theorem continuous_ek_deriv (x : ℝ) :
    Continuous (fun ξ : ℝ => -(zw ξ) * Complex.exp (-(zw ξ) * (x : ℂ)) * chiFourier ξ) :=
  (continuous_zw.neg.mul ((continuous_zw.neg.mul continuous_const).cexp)).mul
    continuous_chiFourier

private theorem integrable_ek_mul (x : ℝ) :
    Integrable (fun ξ : ℝ => Complex.exp (-(zw ξ) * (x : ℂ)) * chiFourier ξ) :=
  (integrable_chiFourier.norm.const_mul (Real.exp (-x))).mono'
    (continuous_ek_mul x).aestronglyMeasurable
    (ae_of_all _ fun ξ => by rw [norm_mul, norm_ek])

private theorem integrable_weight :
    Integrable (fun ξ : ℝ => (1 + 2 * Real.pi * |ξ|) * ‖chiFourier ξ‖) := by
  refine (integrable_chiFourier.norm.add
    ((integrable_pow_mul_norm_chiFourier 1).const_mul (2 * Real.pi))).congr
    (ae_of_all _ fun ξ => ?_)
  simp only [Pi.add_apply, pow_one]
  ring

private theorem integrable_a :
    Integrable (fun ξ : ℝ => ‖zw ξ‖ * ‖chiFourier ξ‖) :=
  integrable_weight.mono' ((continuous_zw.norm).mul continuous_chiFourier.norm).aestronglyMeasurable
    (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (norm_zw_le ξ) (norm_nonneg _))

/-! ### Fourier inversion with an exponential damping -/

private theorem chiExp_eq_integral (x : ℝ) :
    chiExp x = ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (ξ * x)) * Complex.I) * chiFourier ξ := by
  have h : (𝓕⁻ (𝓕 chiExpSchwartz)) x = chiExpSchwartz x := by
    rw [FourierPair.fourierInv_fourier_eq]
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  simp only [Real.inner_apply, smul_eq_mul] at h
  exact h.symm

private theorem chi_eq_integral_exp (x : ℝ) :
    ((chi x : ℝ) : ℂ) = ∫ ξ : ℝ, Complex.exp (-(zw ξ) * (x : ℂ)) * chiFourier ξ := by
  have hx : ((chi x : ℝ) : ℂ) = Complex.exp (-(x : ℂ)) * chiExp x := by
    rw [chiExp, Complex.ofReal_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hx, chiExp_eq_integral x, ← integral_const_mul]
  congr 1
  funext ξ
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  unfold zw
  push_cast
  ring

private theorem natCast_cpow_eq_exp {R : ℝ} {d : ℕ} (hd : 1 ≤ d) (ξ : ℝ) :
    (d : ℂ) ^ (-(((1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ : ℂ)) / (Real.log R : ℂ))) =
      Complex.exp (-(zw ξ) * ((Real.log (d : ℝ) / Real.log R : ℝ) : ℂ)) := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hd0, ← Complex.natCast_log]
  congr 1
  generalize Real.log (d : ℝ) = a
  generalize Real.log R = L
  rw [Complex.ofReal_div]
  unfold zw
  ring

/-- **Fourier representation of `χ`** (Conlon–Fox–Zhao (2014), Equation (30)). For `R > 1` and
`d ≥ 1`, `χ(log d / log R) = ∫ d^{-(1 - 2π i ξ)/log R} chiFourier(ξ) dξ`. The identity holds for
every real `R`; the hypothesis `R > 1` is the source's setting and is not used. -/
public theorem chi_eq_fourier_integral {R : ℝ} (_hR : 1 < R) {d : ℕ} (hd : 1 ≤ d) :
    (chi (Real.log (d : ℝ) / Real.log R) : ℂ) =
      ∫ ξ : ℝ, ((d : ℂ) ^ (-(((1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ : ℂ)) /
        (Real.log R : ℂ)))) * chiFourier ξ := by
  simp_rw [natCast_cpow_eq_exp hd]
  exact chi_eq_integral_exp _

/-- **Truncated Fourier representation of `χ`.** For every `A` there is `C > 0` such that for all
`R` with `Real.exp 1 ≤ R` and all `d` with `1 ≤ d`, truncating the integral of
`chi_eq_fourier_integral` to `|ξ| ≤ √(log R)` costs at most
`C * d ^ (-1 / log R) * (log R) ^ (-A)`. -/
public theorem chi_truncated_fourier_approx (A : ℕ) :
    ∃ C > 0, ∀ {R : ℝ}, Real.exp 1 ≤ R → ∀ {d : ℕ}, 1 ≤ d →
      ‖(chi (Real.log (d : ℝ) / Real.log R) : ℂ) -
          ∫ ξ in Set.Icc (-Real.sqrt (Real.log R)) (Real.sqrt (Real.log R)),
            ((d : ℂ) ^ (-(((1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ : ℂ)) /
              (Real.log R : ℂ)))) * chiFourier ξ‖ ≤
        C * (d : ℝ) ^ (-(1 / Real.log R)) * (Real.log R) ^ (-(A : ℝ)) := by
  set I := ∫ ξ : ℝ, |ξ| ^ (2 * A) * ‖chiFourier ξ‖ with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun ξ => by positivity
  have hIint := integrable_pow_mul_norm_chiFourier (2 * A)
  refine ⟨1 + I, by linarith, ?_⟩
  intro R hR d hd
  simp_rw [natCast_cpow_eq_exp hd]
  have hL : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hR
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set L := Real.log R with hLdef
  have hLpos : 0 < L := by linarith
  set x₀ := Real.log (d : ℝ) / L with hx₀
  have hdx : (d : ℝ) ^ (-(1 / L)) = Real.exp (-x₀) := by
    rw [Real.rpow_def_of_pos hd0, hx₀]
    congr 1
    ring
  have hS : MeasurableSet (Icc (-Real.sqrt L) (Real.sqrt L)) := measurableSet_Icc
  rw [chi_eq_integral_exp x₀, ← integral_add_compl hS (integrable_ek_mul x₀),
    add_sub_cancel_left, hdx]
  have hLA : L ^ (-(A : ℝ)) = (L ^ A)⁻¹ := by
    rw [Real.rpow_neg hLpos.le, Real.rpow_natCast]
  have hLApos : 0 < L ^ A := pow_pos hLpos A
  have hbound : ∀ ξ ∈ (Icc (-Real.sqrt L) (Real.sqrt L))ᶜ,
      ‖Complex.exp (-(zw ξ) * (x₀ : ℂ)) * chiFourier ξ‖ ≤
        Real.exp (-x₀) * (L ^ (-(A : ℝ)) * (|ξ| ^ (2 * A) * ‖chiFourier ξ‖)) := by
    intro ξ hξ
    have hlt : Real.sqrt L < |ξ| := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hξ
      rcases hξ with h | h
      · exact lt_abs.2 (Or.inr (by linarith))
      · exact lt_abs.2 (Or.inl h)
    have hpow : L ^ A ≤ |ξ| ^ (2 * A) := by
      rw [pow_mul, ← Real.sq_sqrt hLpos.le]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt.le 2) A
    rw [norm_mul, norm_ek, hLA, ← mul_assoc ((L ^ A)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [inv_mul_eq_div, one_le_div hLApos]
    exact hpow
  have hgint : Integrable (fun ξ : ℝ =>
      Real.exp (-x₀) * (L ^ (-(A : ℝ)) * (|ξ| ^ (2 * A) * ‖chiFourier ξ‖))) :=
    (hIint.const_mul _).const_mul _
  have hel : 0 ≤ Real.exp (-x₀) * L ^ (-(A : ℝ)) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hLpos.le _)
  calc ‖∫ ξ in (Icc (-Real.sqrt L) (Real.sqrt L))ᶜ,
          Complex.exp (-(zw ξ) * (x₀ : ℂ)) * chiFourier ξ‖
      ≤ ∫ ξ in (Icc (-Real.sqrt L) (Real.sqrt L))ᶜ,
          Real.exp (-x₀) * (L ^ (-(A : ℝ)) * (|ξ| ^ (2 * A) * ‖chiFourier ξ‖)) :=
        norm_integral_le_of_norm_le hgint.integrableOn
          ((ae_restrict_iff' hS.compl).2 (ae_of_all _ hbound))
    _ ≤ ∫ ξ : ℝ, Real.exp (-x₀) * (L ^ (-(A : ℝ)) * (|ξ| ^ (2 * A) * ‖chiFourier ξ‖)) :=
        setIntegral_le_integral hgint (ae_of_all _ fun ξ =>
          mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (Real.rpow_nonneg hLpos.le _) (by positivity)))
    _ = Real.exp (-x₀) * L ^ (-(A : ℝ)) * I := by
        rw [integral_const_mul, integral_const_mul]
        ring
    _ ≤ (1 + I) * Real.exp (-x₀) * L ^ (-(A : ℝ)) := by nlinarith

/-! ### Differentiating under the integral sign -/

private theorem hasDerivAt_ek (ξ x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (-(zw ξ) * (y : ℂ)))
      (-(zw ξ) * Complex.exp (-(zw ξ) * (x : ℂ))) x := by
  have h : HasDerivAt (fun y : ℝ => Complex.exp (-(zw ξ) * (y : ℂ)))
      (Complex.exp (-(zw ξ) * (x : ℂ)) * (-(zw ξ) * 1)) x :=
    (((hasDerivAt_id (x : ℂ)).const_mul (-(zw ξ))).cexp).comp_ofReal
  convert h using 1
  ring

private theorem norm_ek_deriv_le {x₀ x : ℝ} (hx : x ∈ Metric.ball x₀ 1) (ξ : ℝ) :
    ‖-(zw ξ) * Complex.exp (-(zw ξ) * (x : ℂ)) * chiFourier ξ‖ ≤
      Real.exp (-x₀ + 1) * ((1 + 2 * Real.pi * |ξ|) * ‖chiFourier ξ‖) := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  rw [norm_mul, norm_mul, norm_neg, norm_ek]
  have h1 : Real.exp (-x) ≤ Real.exp (-x₀ + 1) := Real.exp_le_exp.2 (by linarith [hx.1])
  calc ‖zw ξ‖ * Real.exp (-x) * ‖chiFourier ξ‖
      ≤ (1 + 2 * Real.pi * |ξ|) * Real.exp (-x₀ + 1) * ‖chiFourier ξ‖ :=
        mul_le_mul (mul_le_mul (norm_zw_le ξ) h1 (by positivity) (by positivity)) le_rfl
          (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The function `-χ'`, cast to `ℂ`. -/
private noncomputable def phi (x : ℝ) : ℂ := -((deriv chi x : ℝ) : ℂ)

private theorem continuous_phi : Continuous phi :=
  (Complex.continuous_ofReal.comp continuous_deriv_chi).neg

/-- The integrand `(1 - 2π i ξ) e^{-(1 - 2π i ξ) x} chiFourier(ξ)`. -/
private noncomputable def kerG (ξ x : ℝ) : ℂ :=
  zw ξ * Complex.exp (-(zw ξ) * (x : ℂ)) * chiFourier ξ

private theorem integral_kerG (x₀ : ℝ) : ∫ ξ : ℝ, kerG ξ x₀ = phi x₀ := by
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (x : ℝ) (ξ : ℝ) => Complex.exp (-(zw ξ) * (x : ℂ)) * chiFourier ξ)
    (F' := fun (x : ℝ) (ξ : ℝ) => -(zw ξ) * Complex.exp (-(zw ξ) * (x : ℂ)) * chiFourier ξ)
    (x₀ := x₀)
    (bound := fun ξ => Real.exp (-x₀ + 1) * ((1 + 2 * Real.pi * |ξ|) * ‖chiFourier ξ‖))
    (Metric.ball_mem_nhds x₀ one_pos)
    (Filter.Eventually.of_forall fun x => (continuous_ek_mul x).aestronglyMeasurable)
    (integrable_ek_mul x₀)
    (continuous_ek_deriv x₀).aestronglyMeasurable
    (ae_of_all _ fun ξ x hx => norm_ek_deriv_le hx ξ)
    (integrable_weight.const_mul _)
    (ae_of_all _ fun ξ x _ => (hasDerivAt_ek ξ x).mul_const (chiFourier ξ))
  have heq : (fun x : ℝ => ∫ ξ : ℝ, Complex.exp (-(zw ξ) * (x : ℂ)) * chiFourier ξ) =
      fun x => ((chi x : ℝ) : ℂ) :=
    funext fun x => (chi_eq_integral_exp x).symm
  have hchi : HasDerivAt (fun x : ℝ => ((chi x : ℝ) : ℂ)) ((deriv chi x₀ : ℝ) : ℂ) x₀ :=
    (differentiable_chi x₀).hasDerivAt.ofReal_comp
  have h2 := hmain.2
  rw [heq] at h2
  have huniq := h2.unique hchi
  unfold phi
  rw [← huniq, ← integral_neg]
  congr 1
  funext ξ
  unfold kerG
  ring

private theorem norm_kerG (ξ x : ℝ) :
    ‖kerG ξ x‖ = Real.exp (-x) * (‖zw ξ‖ * ‖chiFourier ξ‖) := by
  unfold kerG
  rw [norm_mul, norm_mul, norm_ek]
  ring

private theorem norm_phi_le (x : ℝ) :
    ‖phi x‖ ≤ Real.exp (-x) * ∫ ξ : ℝ, ‖zw ξ‖ * ‖chiFourier ξ‖ := by
  rw [← integral_kerG, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (integrable_a.const_mul _)
    (ae_of_all _ fun ξ => (norm_kerG ξ x).le)

private theorem continuous_kerG₂ : Continuous (fun p : ℝ × ℝ => kerG p.1 p.2) := by
  unfold kerG
  exact ((continuous_zw.comp continuous_fst).mul
    (((continuous_zw.comp continuous_fst).neg.mul
      (Complex.continuous_ofReal.comp continuous_snd)).cexp)).mul
    (continuous_chiFourier.comp continuous_fst)

/-! ### The double integral -/

/-- The integrand of the double integral in Conlon–Fox–Zhao (2014), Equation (38). -/
private noncomputable def kern (ξ ξ' : ℝ) : ℂ :=
  zw ξ * zw ξ' / ((2 : ℂ) - 2 * ↑Real.pi * Complex.I * ((ξ : ℂ) + (ξ' : ℂ))) *
    chiFourier ξ * chiFourier ξ'

private theorem den_eq (ξ ξ' : ℝ) :
    (2 : ℂ) - 2 * ↑Real.pi * Complex.I * ((ξ : ℂ) + (ξ' : ℂ)) = zw ξ + zw ξ' := by
  unfold zw
  ring

private theorem kern_eq_integral (ξ ξ' : ℝ) :
    kern ξ ξ' = ∫ x in Ioi (0 : ℝ), kerG ξ x * kerG ξ' x := by
  have hre : (-(zw ξ + zw ξ')).re < 0 := by
    simp only [Complex.neg_re, Complex.add_re, zw_re]
    norm_num
  have hfun : (fun x : ℝ => kerG ξ x * kerG ξ' x) = fun x : ℝ =>
      (zw ξ * chiFourier ξ * (zw ξ' * chiFourier ξ')) *
        Complex.exp (-(zw ξ + zw ξ') * (x : ℂ)) := by
    funext x
    unfold kerG
    rw [show -(zw ξ + zw ξ') * (x : ℂ) = -(zw ξ) * x + -(zw ξ') * x by ring, Complex.exp_add]
    ring
  rw [hfun, integral_const_mul, integral_exp_mul_complex_Ioi hre 0, kern, den_eq]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div_neg_eq, one_div]
  ring

private theorem integrable_step₃ (ξ : ℝ) :
    Integrable (Function.uncurry fun (ξ' x : ℝ) => kerG ξ x * kerG ξ' x)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hexp : Integrable (fun x : ℝ =>
      (‖zw ξ‖ * ‖chiFourier ξ‖) * Real.exp (-2 * x)) (volume.restrict (Ioi (0 : ℝ))) :=
    (exp_neg_integrableOn_Ioi 0 two_pos).const_mul _
  refine (integrable_a.mul_prod hexp).mono'
    ((continuous_kerG₂.comp (continuous_const.prodMk continuous_snd)).mul
      continuous_kerG₂).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  change ‖kerG ξ p.2 * kerG p.1 p.2‖ ≤ _
  rw [norm_mul, norm_kerG, norm_kerG]
  apply le_of_eq
  rw [show -2 * p.2 = -p.2 + -p.2 by ring, Real.exp_add]
  ring

private theorem integrable_step₄ :
    Integrable (Function.uncurry fun (ξ x : ℝ) => kerG ξ x * phi x)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  set K := ∫ ξ : ℝ, ‖zw ξ‖ * ‖chiFourier ξ‖
  have hexp : Integrable (fun x : ℝ => K * Real.exp (-2 * x))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (exp_neg_integrableOn_Ioi 0 two_pos).const_mul _
  refine (integrable_a.mul_prod hexp).mono'
    (continuous_kerG₂.mul (continuous_phi.comp continuous_snd)).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  change ‖kerG p.1 p.2 * phi p.2‖ ≤ _
  rw [norm_mul, norm_kerG]
  calc Real.exp (-p.2) * (‖zw p.1‖ * ‖chiFourier p.1‖) * ‖phi p.2‖
      ≤ Real.exp (-p.2) * (‖zw p.1‖ * ‖chiFourier p.1‖) * (Real.exp (-p.2) * K) :=
        mul_le_mul_of_nonneg_left (norm_phi_le _) (by positivity)
    _ = _ := by
        rw [show -2 * p.2 = -p.2 + -p.2 by ring, Real.exp_add]
        ring

private theorem double_integral_kern : ∫ ξ : ℝ, ∫ ξ' : ℝ, kern ξ ξ' = (cChi : ℂ) := by
  have step : ∀ ξ : ℝ, ∫ ξ' : ℝ, kern ξ ξ' = ∫ x in Ioi (0 : ℝ), kerG ξ x * phi x := by
    intro ξ
    calc ∫ ξ' : ℝ, kern ξ ξ'
        = ∫ ξ' : ℝ, ∫ x in Ioi (0 : ℝ), kerG ξ x * kerG ξ' x :=
          integral_congr_ae (Filter.Eventually.of_forall (kern_eq_integral ξ))
      _ = ∫ x in Ioi (0 : ℝ), ∫ ξ' : ℝ, kerG ξ x * kerG ξ' x :=
          integral_integral_swap (integrable_step₃ ξ)
      _ = ∫ x in Ioi (0 : ℝ), kerG ξ x * phi x := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
          simp only [integral_const_mul, integral_kerG]
  have hx : ∀ x : ℝ, ∫ ξ : ℝ, kerG ξ x * phi x = ((deriv chi x ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [integral_mul_const, integral_kerG]
    unfold phi
    push_cast
    ring
  calc ∫ ξ : ℝ, ∫ ξ' : ℝ, kern ξ ξ'
      = ∫ ξ : ℝ, ∫ x in Ioi (0 : ℝ), kerG ξ x * phi x :=
        integral_congr_ae (Filter.Eventually.of_forall step)
    _ = ∫ x in Ioi (0 : ℝ), ∫ ξ : ℝ, kerG ξ x * phi x :=
        integral_integral_swap integrable_step₄
    _ = ∫ x in Ioi (0 : ℝ), ((deriv chi x ^ 2 : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => hx x
    _ = (cChi : ℂ) := integral_complex_ofReal

/-- **The double-integral normalization** (Conlon–Fox–Zhao (2014), Equation (38)):
`∫∫ (1 - 2π i ξ)(1 - 2π i ξ') / (2 - 2π i (ξ + ξ')) chiFourier(ξ) chiFourier(ξ') dξ dξ' = c_χ`. -/
public theorem double_integral_chiFourier_eq_cChi :
    ∫ ξ : ℝ, ∫ ξ' : ℝ, (((1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ : ℂ)) *
        ((1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ' : ℂ)) /
        ((2 : ℂ) - 2 * ↑Real.pi * Complex.I * ((ξ : ℂ) + (ξ' : ℂ)))) *
        chiFourier ξ * chiFourier ξ' = (cChi : ℂ) :=
  double_integral_kern

private theorem norm_kern_le (ξ ξ' : ℝ) :
    ‖kern ξ ξ'‖ ≤ (‖zw ξ‖ * ‖chiFourier ξ‖) * (‖zw ξ'‖ * ‖chiFourier ξ'‖) := by
  have hD : 2 ≤ ‖(2 : ℂ) - 2 * ↑Real.pi * Complex.I * ((ξ : ℂ) + (ξ' : ℂ))‖ := by
    rw [den_eq]
    calc (2 : ℝ) = |(zw ξ + zw ξ').re| := by
          rw [Complex.add_re, zw_re, zw_re]
          norm_num
      _ ≤ _ := Complex.abs_re_le_norm _
  have h1 : ‖zw ξ‖ * ‖zw ξ'‖ /
      ‖(2 : ℂ) - 2 * ↑Real.pi * Complex.I * ((ξ : ℂ) + (ξ' : ℂ))‖ ≤ ‖zw ξ‖ * ‖zw ξ'‖ :=
    div_le_self (by positivity) (by linarith)
  unfold kern
  rw [norm_mul, norm_mul, norm_div, norm_mul]
  calc ‖zw ξ‖ * ‖zw ξ'‖ / ‖(2 : ℂ) - 2 * ↑Real.pi * Complex.I * ((ξ : ℂ) + (ξ' : ℂ))‖ *
        ‖chiFourier ξ‖ * ‖chiFourier ξ'‖
      ≤ ‖zw ξ‖ * ‖zw ξ'‖ * ‖chiFourier ξ‖ * ‖chiFourier ξ'‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
          (norm_nonneg _)
    _ = _ := by ring

private theorem continuous_kern₂ : Continuous (fun p : ℝ × ℝ => kern p.1 p.2) := by
  have hD : Continuous (fun p : ℝ × ℝ =>
      (2 : ℂ) - 2 * ↑Real.pi * Complex.I * ((p.1 : ℂ) + (p.2 : ℂ))) := by fun_prop
  have hD0 : ∀ p : ℝ × ℝ,
      (2 : ℂ) - 2 * ↑Real.pi * Complex.I * ((p.1 : ℂ) + (p.2 : ℂ)) ≠ 0 := fun p => by
    rw [den_eq]
    exact zw_add_ne_zero _ _
  unfold kern
  exact ((((continuous_zw.comp continuous_fst).mul (continuous_zw.comp continuous_snd)).div
    hD hD0).mul (continuous_chiFourier.comp continuous_fst)).mul
    (continuous_chiFourier.comp continuous_snd)

private theorem integrable_kern :
    Integrable (fun p : ℝ × ℝ => kern p.1 p.2) ((volume : Measure ℝ).prod volume) :=
  (integrable_a.mul_prod integrable_a).mono' continuous_kern₂.aestronglyMeasurable
    (ae_of_all _ fun p => norm_kern_le p.1 p.2)

/-- The double integral of `double_integral_chiFourier_eq_cChi`, taken over the squares
`[-T, T]²`, tends to `c_χ` as `T → ∞`. -/
public theorem double_integral_chiFourier_truncated_tendsto :
    Filter.Tendsto (fun T : ℝ => ∫ ξ in Set.Icc (-T) T, ∫ ξ' in Set.Icc (-T) T,
      (((1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ : ℂ)) *
        ((1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ' : ℂ)) /
        ((2 : ℂ) - 2 * ↑Real.pi * Complex.I * ((ξ : ℂ) + (ξ' : ℂ)))) *
        chiFourier ξ * chiFourier ξ') Filter.atTop (nhds (cChi : ℂ)) := by
  change Tendsto (fun T : ℝ => ∫ ξ in Icc (-T) T, ∫ ξ' in Icc (-T) T, kern ξ ξ') atTop
    (𝓝 (cChi : ℂ))
  have hfull : ∫ p, kern p.1 p.2 ∂((volume : Measure ℝ).prod volume) = (cChi : ℂ) := by
    rw [integral_prod _ integrable_kern]
    exact double_integral_kern
  have htr : ∀ T : ℝ, ∫ p, (Icc (-T) T ×ˢ Icc (-T) T).indicator
      (fun p : ℝ × ℝ => kern p.1 p.2) p ∂((volume : Measure ℝ).prod volume) =
      ∫ ξ in Icc (-T) T, ∫ ξ' in Icc (-T) T, kern ξ ξ' := by
    intro T
    rw [integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    exact setIntegral_prod _ integrable_kern.integrableOn
  rw [← hfull]
  refine (Filter.tendsto_congr htr).1 ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => (‖zw p.1‖ * ‖chiFourier p.1‖) * (‖zw p.2‖ * ‖chiFourier p.2‖))
    ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun T =>
      continuous_kern₂.aestronglyMeasurable.indicator (measurableSet_Icc.prod measurableSet_Icc)
  · exact Filter.Eventually.of_forall fun T => ae_of_all _ fun p =>
      (norm_indicator_le_norm_self _ _).trans (norm_kern_le p.1 p.2)
  · exact integrable_a.mul_prod integrable_a
  · refine ae_of_all _ fun p => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max |p.1| |p.2|)] with T hT
    have hp : p ∈ Icc (-T) T ×ˢ Icc (-T) T :=
      ⟨abs_le.1 ((le_max_left _ _).trans hT), abs_le.1 ((le_max_right _ _).trans hT)⟩
    exact (indicator_of_mem hp (fun q : ℝ × ℝ => kern q.1 q.2)).symm

/-- The normalizing constant `c_χ` is positive. -/
public theorem cChi_pos : 0 < cChi := by
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope chi zero_lt_one
    differentiable_chi.continuous.continuousOn differentiable_chi.differentiableOn
  have h1 : chi 1 = 0 := chi_eq_zero_of_one_le_abs (by simp)
  rw [h1, chi_zero] at hcd
  norm_num at hcd
  have hcont : Continuous (fun x => deriv chi x ^ 2) := continuous_deriv_chi.pow 2
  have hcs : HasCompactSupport (fun x => deriv chi x ^ 2) :=
    hasCompactSupport_chi.deriv.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
  have hint : IntegrableOn (fun x => deriv chi x ^ 2) (Ioi 0) :=
    (hcont.integrable_of_hasCompactSupport hcs).integrableOn
  unfold cChi
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) hint]
  exact (hcont.isOpen_support.inter isOpen_Ioi).measure_pos volume
    ⟨c, by simp [Function.mem_support, hcd], hc.1⟩

end

end MathlibExt.NumberTheory.GreenTao
