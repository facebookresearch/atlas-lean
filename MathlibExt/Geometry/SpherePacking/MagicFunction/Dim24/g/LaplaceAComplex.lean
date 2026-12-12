/-
Copyright (c) 2025 Auguste Poiroux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Auguste Poiroux, Chris Birkbeck
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/g/CohnElkies/AnotherIntegral/A/IntegralLemmas.lean` and
`SpherePacking/UpperBound.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking`; adapted to dimension 24 (the kernel `φ` of
Cohn, Kumar, Miller, Radchenko and Viazovska); split the source file into several files; adapted the
proofs to the current Mathlib API.
-/

module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.LaplaceA
import MathlibExt.Analysis.Distribution.RadialSchwartzCutoff

/-!
# The complex-analytic extension of `a₂₄'`

The six contour pieces `I₂₄₁', …, I₂₄₆'` of the `+1` eigenfunction [CKMRV, (2.6)] make sense for
a complex parameter `u`: the first five are integrals over `[0, 1]` of bounded functions times
`e^{u k(t)}`, and the last one is `∫_{t ≥ 1} φ(it) e^{-πut} dt` with `φ(it)` bounded. Their sum
`aPrimeC₂₄` is analytic on the right half-plane and restricts to `a₂₄'` on `ℝ`. This is what the
analytic continuation of the "another integral" representation [CKMRV, (2.10)] needs.

## Main definitions

* `aPrimeC₂₄`: the complex-parameter extension of `a₂₄'`.

## Main statements

* `differentiableOn_integral_Ici_one_mul_exp`: `u ↦ ∫_{t ≥ 1} g(t) e^{-πut} dt` is holomorphic on
  the right half-plane for bounded continuous `g`.
* `aPrimeC₂₄_ofReal`, `aPrimeC₂₄_analyticOnNhd`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 2.
-/

open Complex (rightHalfPlane isOpen_rightHalfPlane)

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped Topology Interval
open Complex Real MeasureTheory Filter Set
open MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies.IntegralReps
  (differentiableAt_intervalIntegral_mul_exp)

noncomputable section

/-- Let $g : \mathbb{R} \to \mathbb{C}$ be continuous on $[1, \infty)$ with
$\lvert g(t)\rvert \le M$ for all $t \ge 1$. Then
$u \mapsto \int_{[1, \infty)} g(t)\, e^{u (-\pi t)}\, dt$ is complex
differentiable at every point of the right half-plane
$\{u \in \mathbb{C} : \operatorname{Re} u > 0\}$. -/
public lemma differentiableOn_integral_Ici_one_mul_exp {g : ℝ → ℂ} {M : ℝ}
    (hg_cont : ContinuousOn g (Ici (1 : ℝ))) (hg_bound : ∀ t : ℝ, 1 ≤ t → ‖g t‖ ≤ M) :
    DifferentiableOn ℂ (fun u => ∫ t in Ici (1 : ℝ), g t * cexp (u * (-(π : ℂ) * (t : ℂ))))
      rightHalfPlane := fun u0 hu0 => by
  have hu0re : 0 < u0.re := by simpa [rightHalfPlane] using hu0
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ici (1 : ℝ))
  let k : ℝ → ℂ := fun t => (-(π : ℂ)) * (t : ℂ)
  let F : ℂ → ℝ → ℂ := fun u t => g t * cexp (u * k t)
  let F' : ℂ → ℝ → ℂ := fun u t => g t * k t * cexp (u * k t)
  have hk_cont : ContinuousOn k (Ici (1 : ℝ)) := by fun_prop
  have hExp : ∀ u : ℂ, ContinuousOn (fun t : ℝ => cexp (u * k t)) (Ici (1 : ℝ)) :=
    fun u => ContinuousOn.cexp (continuousOn_const.mul hk_cont)
  have hF_meas : ∀ᶠ u in 𝓝 u0, AEStronglyMeasurable (F u) μ := .of_forall fun u =>
    (hg_cont.fun_mul (hExp u)).aestronglyMeasurable (μ := volume) measurableSet_Ici
  have hF'_meas : AEStronglyMeasurable (F' u0) μ := by
    simpa [F', μ, mul_assoc] using ((hg_cont.fun_mul hk_cont).fun_mul
      (hExp u0)).aestronglyMeasurable (μ := volume) measurableSet_Ici
  have hk_re (t : ℝ) : (k t).re = -Real.pi * t := by simp [k]
  have hk_im (t : ℝ) : (k t).im = 0 := by simp [k]
  have hF_int : Integrable (F u0) μ := by
    let b : ℝ := Real.pi * u0.re
    refine Integrable.mono' (by
      simpa [μ, IntegrableOn, pow_zero, one_mul] using
        ((MathlibExt.RadialSchwartz.integrableOn_pow_mul_exp_neg_mul_Ici (n := 0) (b := b)
          (by positivity)) : IntegrableOn _ _ (volume : Measure ℝ)).const_mul M :
      Integrable (fun t : ℝ => M * Real.exp (-b * t)) μ) hF_meas.self_of_nhds
      ((ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun t ht => ?_)
    have hexp : ‖cexp (u0 * k t)‖ = Real.exp (-b * t) := by
      rw [Complex.norm_exp]; congr 1; simp [mul_re, hk_re, hk_im, b]; ring
    rw [show ‖F u0 t‖ = ‖g t‖ * ‖cexp (u0 * k t)‖ by simp [F], hexp]
    exact mul_le_mul_of_nonneg_right (hg_bound t ht) (Real.exp_pos _).le
  let ε : ℝ := u0.re / 2
  have ε_pos : 0 < ε := div_pos hu0re (by norm_num)
  let b : ℝ := Real.pi * ε
  let bound : ℝ → ℝ := fun t => (M * Real.pi) * t * Real.exp (-b * t)
  have bound_int : Integrable bound μ := by
    simpa [μ, IntegrableOn, bound, mul_assoc, mul_left_comm, mul_comm] using
      (by simpa [pow_one] using
          (MathlibExt.RadialSchwartz.integrableOn_pow_mul_exp_neg_mul_Ici (n := 1) (b := b)
            (by positivity)) :
        IntegrableOn (fun t : ℝ => t * Real.exp (-b * t)) (Ici (1 : ℝ))
          (volume : Measure ℝ)).const_mul (M * Real.pi)
  have hre_lower : ∀ u : ℂ, u ∈ Metric.ball u0 ε → (u0.re / 2) ≤ u.re := fun u hu => by
    have hu' : ‖u - u0‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hre : |u.re - u0.re| ≤ ‖u - u0‖ := by simpa using abs_re_le_norm (u - u0)
    have := (abs_le.1 (hre.trans hu'.le)).1
    simp only [ε] at this
    linarith
  have h_bound : ∀ᵐ t ∂μ, ∀ u ∈ Metric.ball u0 ε, ‖F' u t‖ ≤ bound t :=
    (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun t ht u hu => by
      have ht0 : 0 ≤ t := le_trans (by norm_num) ht
      have hexp_le : ‖cexp (u * k t)‖ ≤ Real.exp (-b * t) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.2 ?_
        have h1 : (u * k t).re = -Real.pi * u.re * t := by simp [mul_re, hk_re, hk_im]; ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left (hre_lower u hu)
          (mul_nonneg Real.pi_pos.le ht0)
        simp only [b, ε]
        nlinarith
      have hk_norm : ‖k t‖ = Real.pi * t := by
        simp [k, Complex.norm_real, abs_of_nonneg Real.pi_pos.le, abs_of_nonneg ht0]
      calc ‖F' u t‖ = ‖g t‖ * (‖k t‖ * ‖cexp (u * k t)‖) := by simp [F', mul_assoc]
        _ ≤ M * ((Real.pi * t) * Real.exp (-b * t)) :=
            mul_le_mul (hg_bound t ht)
              (mul_le_mul (le_of_eq hk_norm) hexp_le (norm_nonneg _)
                (mul_nonneg Real.pi_pos.le ht0)) (by positivity)
              ((norm_nonneg _).trans (hg_bound t ht))
        _ = bound t := by simp only [bound]; ring
  have h_diff : ∀ᵐ t ∂μ, ∀ u ∈ Metric.ball u0 ε,
      HasDerivAt (fun u : ℂ => F u t) (F' u t) u :=
    .of_forall fun t u _ => by simpa [F, F', mul_assoc, mul_left_comm, mul_comm] using
      (HasDerivAt.comp u (Complex.hasDerivAt_exp (u * k t))
        (hasDerivAt_mul_const (k t) (x := u))).const_mul (g t)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (x₀ := u0) (s := Metric.ball u0 ε) (hs := Metric.ball_mem_nhds u0 ε_pos)
    (bound := bound) (hF_meas := hF_meas) (hF_int := hF_int) (hF'_meas := hF'_meas)
    (h_bound := h_bound) (bound_integrable := bound_int) (h_diff := h_diff)
  exact h.2.differentiableAt.differentiableWithinAt

/-! ### The complexified pieces -/

/-- The piece `I₂₄₁'` with a complex parameter: for $u \in \mathbb{C}$,
$\int_0^1 (-i)\, \varphi(-1/(it))\, t^{10} e^{-\pi i u} e^{-\pi u t}\, dt$, where $\varphi$
(`φ₂₄''`) is extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def I₂₄₁'C (u : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, -I * φ₂₄'' (-1 / (I * t)) * (t : ℂ) ^ 10 * cexp (-π * I * u) *
    cexp (-π * u * t)

/-- The piece `I₂₄₂'` with a complex parameter: for $u \in \mathbb{C}$,
$\int_0^1 \varphi(-1/(t+i))\, (t+i)^{10} e^{-\pi i u} e^{\pi i u t} e^{-\pi u}\, dt$, where
$\varphi$ (`φ₂₄''`) is extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def I₂₄₂'C (u : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, φ₂₄'' (-1 / (t + I)) * ((t : ℂ) + I) ^ 10 * cexp (-π * I * u) *
    cexp (π * I * u * t) * cexp (-π * u)

/-- The piece `I₂₄₃'` with a complex parameter: for $u \in \mathbb{C}$,
$\int_0^1 (-i)\, \varphi(-1/(it))\, t^{10} e^{\pi i u} e^{-\pi u t}\, dt$, where $\varphi$
(`φ₂₄''`) is extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def I₂₄₃'C (u : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, -I * φ₂₄'' (-1 / (I * t)) * (t : ℂ) ^ 10 * cexp (π * I * u) *
    cexp (-π * u * t)

/-- The piece `I₂₄₄'` with a complex parameter: for $u \in \mathbb{C}$,
$\int_0^1 (-1)\, \varphi(-1/(i - t))\, (i - t)^{10} e^{\pi i u} e^{-\pi i u t} e^{-\pi u}\, dt$,
where $\varphi$ (`φ₂₄''`) is extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def I₂₄₄'C (u : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, -1 * φ₂₄'' (-1 / (-t + I)) * (-(t : ℂ) + I) ^ 10 * cexp (π * I * u) *
    cexp (-π * I * u * t) * cexp (-π * u)

/-- The piece `I₂₄₅'` with a complex parameter: for $u \in \mathbb{C}$,
$-2 \int_0^1 (-i)\, \varphi(-1/(it))\, t^{10} e^{-\pi u t}\, dt$, where $\varphi$ (`φ₂₄''`) is
extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def I₂₄₅'C (u : ℂ) : ℂ :=
  -2 * ∫ t in (0 : ℝ)..1, -I * φ₂₄'' (-1 / (I * t)) * (t : ℂ) ^ 10 * cexp (-π * u * t)

/-- The piece `I₂₄₆'` with a complex parameter: for $u \in \mathbb{C}$,
$2 \int_{[1, \infty)} i\, \varphi(it)\, e^{-\pi u t}\, dt$, where $\varphi$ (`φ₂₄''`) is extended
by $0$ outside $\mathbb{H}$ (a non-integrable integrand gives the value $0$). -/
@[expose] public def I₂₄₆'C (u : ℂ) : ℂ :=
  2 * ∫ t in Ici (1 : ℝ), I * φ₂₄'' (I * t) * cexp (-π * u * t)

/-- The complex-parameter extension of the radial profile `a₂₄'` of [CKMRV, (2.6)]: for
$u \in \mathbb{C}$, the sum `I₂₄₁'C u + ⋯ + I₂₄₆'C u` of the six complexified contour pieces. It
is analytic on the right half-plane (`aPrimeC₂₄_analyticOnNhd`) and restricts to `a₂₄'` on real
parameters (`aPrimeC₂₄_ofReal`). -/
@[expose] public def aPrimeC₂₄ (u : ℂ) : ℂ :=
  I₂₄₁'C u + I₂₄₂'C u + I₂₄₃'C u + I₂₄₄'C u + I₂₄₅'C u + I₂₄₆'C u

/-- For every real $u$, `aPrimeC₂₄` at $u$ equals the radial profile $a'_{24}(u)$ (`a₂₄'`). -/
public lemma aPrimeC₂₄_ofReal (u : ℝ) : aPrimeC₂₄ (u : ℂ) = a₂₄' u := by
  simp [aPrimeC₂₄, a₂₄', I₂₄₁'C, I₂₄₂'C, I₂₄₃'C, I₂₄₄'C, I₂₄₅'C, I₂₄₆'C, I₂₄₁'_eq, I₂₄₂'_eq,
    I₂₄₃'_eq, I₂₄₄'_eq, I₂₄₅'_eq, I₂₄₆'_eq]

/-! ### Holomorphy of the pieces -/

private lemma neg_one_div_I_mul (t : ℝ) : (-1 : ℂ) / (I * t) = I / t := by
  rw [mul_comm I (t : ℂ)]; simp [div_eq_mul_inv]

/-- `‖x‖ ≤ 1` for `x ∈ Ι 0 1`. -/
private lemma norm_ofReal_le_one_of_mem_uIoc {t : ℝ} (ht : t ∈ Ι (0 : ℝ) 1) : ‖(t : ℂ)‖ ≤ 1 := by
  have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa using ht
  rw [Complex.norm_real, Real.norm_of_nonneg ht'.1.le]; exact ht'.2

private def base₁ (t : ℝ) : ℂ := -I * φ₂₄'' (I / t) * (t : ℂ) ^ 10

private lemma base₁_continuousOn : ContinuousOn base₁ (Ι (0 : ℝ) 1) :=
  (continuousOn_const.mul (continuousOn_φ₂₄''_I_div.mono fun t ht => by
    simpa using (show t ∈ Ioc (0 : ℝ) 1 by simpa using ht).1)).mul (by fun_prop)

private lemma base₁_bound : ∃ C, ∀ t ∈ Ι (0 : ℝ) 1, ‖base₁ t‖ ≤ C := by
  obtain ⟨C₀, hC₀, hC₀b⟩ := exists_pos_norm_φ₂₄''_le
  refine ⟨C₀, fun t ht => ?_⟩
  have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa using ht
  rw [base₁, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow]
  calc ‖φ₂₄'' (I / t)‖ * ‖(t : ℂ)‖ ^ 10 ≤ C₀ * 1 :=
        mul_le_mul (norm_φ₂₄''_I_div_le_of_le_one hC₀.le hC₀b ht'.1 ht'.2)
          (pow_le_one₀ (norm_nonneg _) (norm_ofReal_le_one_of_mem_uIoc ht)) (by positivity)
          hC₀.le
    _ = C₀ := mul_one _

private lemma integral_base₁_differentiable {k : ℝ → ℂ} {K : ℝ} (hk : Continuous k)
    (hkb : ∀ t ∈ Ι (0 : ℝ) 1, ‖k t‖ ≤ K) :
    Differentiable ℂ (fun u : ℂ => ∫ t in (0 : ℝ)..1, base₁ t * cexp (u * k t)) := fun u0 =>
  let ⟨C, hC⟩ := base₁_bound
  differentiableAt_intervalIntegral_mul_exp u0 C K base₁_continuousOn hk.continuousOn hC hkb

private lemma norm_pi_I_add_le {s : ℂ} (hs : ‖s‖ = 1) {t : ℝ} (ht : t ∈ Ι (0 : ℝ) 1) :
    ‖s * π * I + -π * t‖ ≤ 2 * π := by
  have h1 : ‖s * π * I‖ = π := by simp [hs, abs_of_pos Real.pi_pos]
  have h2 : ‖(-π : ℂ) * t‖ ≤ π := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    nlinarith [norm_ofReal_le_one_of_mem_uIoc ht, Real.pi_pos]
  linarith [norm_add_le (s * π * I) ((-π : ℂ) * t)]

private lemma I₂₄₁'C_differentiable : Differentiable ℂ I₂₄₁'C := by
  have h : I₂₄₁'C = fun u : ℂ => ∫ t in (0 : ℝ)..1,
      base₁ t * cexp (u * ((-1) * π * I + -π * t)) := funext fun u =>
    intervalIntegral.integral_congr fun t _ => by
      simp only [base₁, neg_one_div_I_mul]
      rw [show u * ((-1) * π * I + -π * t) = -π * I * u + -π * u * t by ring, Complex.exp_add]
      ring
  rw [h]
  exact integral_base₁_differentiable (by fun_prop) fun t ht => norm_pi_I_add_le (by simp) ht

private lemma I₂₄₃'C_differentiable : Differentiable ℂ I₂₄₃'C := by
  have h : I₂₄₃'C = fun u : ℂ => ∫ t in (0 : ℝ)..1,
      base₁ t * cexp (u * (1 * π * I + -π * t)) := funext fun u =>
    intervalIntegral.integral_congr fun t _ => by
      simp only [base₁, neg_one_div_I_mul]
      rw [show u * (1 * π * I + -π * t) = π * I * u + -π * u * t by ring, Complex.exp_add]
      ring
  rw [h]
  exact integral_base₁_differentiable (by fun_prop) fun t ht => norm_pi_I_add_le (by simp) ht

private lemma I₂₄₅'C_differentiable : Differentiable ℂ I₂₄₅'C := by
  have h : I₂₄₅'C = fun u : ℂ => -2 * ∫ t in (0 : ℝ)..1, base₁ t * cexp (u * (-π * t)) :=
    funext fun u => by
      simp only [I₂₄₅'C]
      congr 1
      exact intervalIntegral.integral_congr fun t _ => by
        simp only [base₁, neg_one_div_I_mul]
        rw [show u * (-π * t) = -π * u * t by ring]
  rw [h]
  refine (integral_base₁_differentiable (K := π) (by fun_prop) fun t ht => ?_).const_mul _
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  nlinarith [norm_ofReal_le_one_of_mem_uIoc ht, Real.pi_pos]

/-- For `d` continuous with `im d = 1`, `t ↦ φ(-1/d t) (d t)¹⁰` is continuous. -/
private lemma continuous_φ₂₄''_neg_inv_mul_pow {d : ℝ → ℂ} (hd : Continuous d)
    (hd_im : ∀ t, (d t).im = 1) :
    Continuous (fun t : ℝ => φ₂₄'' (-1 / d t) * (d t) ^ 10) := by
  have hden0 : ∀ t : ℝ, d t ≠ 0 := fun t ht0 =>
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [hd_im] using congrArg Complex.im ht0)
  refine Continuous.mul ?_ (hd.pow 10)
  rw [← continuousOn_univ]
  exact φ₂₄''_holo.continuousOn.comp (continuousOn_const.div hd.continuousOn fun t _ => hden0 t)
    fun t _ => by
      have him : ((-1 : ℂ) / d t).im = 1 / Complex.normSq (d t) := by
        rw [show ((-1 : ℂ) / d t).im = -(d t)⁻¹.im from by simp [div_eq_mul_inv],
          Complex.inv_im, hd_im]; field_simp
      change 0 < ((-1 : ℂ) / d t).im
      rw [him]; exact one_div_pos.2 (Complex.normSq_pos.2 (hden0 t))

private lemma integral_cont_differentiable {base k : ℝ → ℂ} {K : ℝ} (hb : Continuous base)
    (hk : Continuous k) (hkb : ∀ t ∈ Ι (0 : ℝ) 1, ‖k t‖ ≤ K) :
    Differentiable ℂ (fun u : ℂ => ∫ t in (0 : ℝ)..1, base t * cexp (u * k t)) := fun u0 => by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hb.continuousOn
  exact differentiableAt_intervalIntegral_mul_exp u0 C K hb.continuousOn hk.continuousOn
    (fun t ht => hC t (by have := (show t ∈ Ioc (0 : ℝ) 1 by simpa using ht); exact
      ⟨this.1.le, this.2⟩)) hkb

private lemma norm_three_pi_le {s₁ s₂ : ℂ} (h₁ : ‖s₁‖ = 1) (h₂ : ‖s₂‖ = 1) {t : ℝ}
    (ht : t ∈ Ι (0 : ℝ) 1) : ‖s₁ * π * I + s₂ * π * I * t + -π‖ ≤ 3 * π := by
  have e1 : ‖s₁ * π * I‖ = π := by simp [h₁, abs_of_pos Real.pi_pos]
  have e2 : ‖s₂ * π * I * t‖ ≤ π := by
    rw [norm_mul, show ‖s₂ * π * I‖ = π by simp [h₂, abs_of_pos Real.pi_pos] ]
    nlinarith [norm_ofReal_le_one_of_mem_uIoc ht, Real.pi_pos]
  have e3 : ‖(-π : ℂ)‖ = π := by simp [abs_of_pos Real.pi_pos]
  linarith [norm_add₃_le (a := s₁ * π * I) (b := s₂ * π * I * t) (c := (-π : ℂ))]

private lemma I₂₄₂'C_differentiable : Differentiable ℂ I₂₄₂'C := by
  have h : I₂₄₂'C = fun u : ℂ => ∫ t in (0 : ℝ)..1,
      (φ₂₄'' (-1 / ((t : ℂ) + I)) * ((t : ℂ) + I) ^ 10) *
        cexp (u * ((-1) * π * I + 1 * π * I * t + -π)) := funext fun u =>
    intervalIntegral.integral_congr fun t _ => by
      rw [show u * ((-1) * π * I + 1 * π * I * t + -π) = -π * I * u + π * I * u * t + -π * u by
        ring, Complex.exp_add, Complex.exp_add]
      ring
  rw [h]
  exact integral_cont_differentiable (continuous_φ₂₄''_neg_inv_mul_pow (by fun_prop)
    fun _ => by simp) (by fun_prop) fun t ht => norm_three_pi_le (by simp) (by simp) ht

private lemma I₂₄₄'C_differentiable : Differentiable ℂ I₂₄₄'C := by
  have h : I₂₄₄'C = fun u : ℂ => ∫ t in (0 : ℝ)..1,
      ((-1) * (φ₂₄'' (-1 / (-(t : ℂ) + I)) * (-(t : ℂ) + I) ^ 10)) *
        cexp (u * (1 * π * I + (-1) * π * I * t + -π)) := funext fun u =>
    intervalIntegral.integral_congr fun t _ => by
      rw [show u * (1 * π * I + (-1) * π * I * t + -π) = π * I * u + -π * I * u * t + -π * u by
        ring, Complex.exp_add, Complex.exp_add]
      ring
  rw [h]
  exact integral_cont_differentiable (continuous_const.mul
    (continuous_φ₂₄''_neg_inv_mul_pow (by fun_prop) fun _ => by simp)) (by fun_prop)
    fun t ht => norm_three_pi_le (by simp) (by simp) ht

private lemma I₂₄₆'C_differentiableOn : DifferentiableOn ℂ I₂₄₆'C rightHalfPlane := by
  obtain ⟨C₀, hC₀, hC₀b⟩ := exists_pos_norm_φ₂₄''_le
  have hcont : ContinuousOn (fun t : ℝ => I * φ₂₄'' (I * t)) (Ici (1 : ℝ)) :=
    continuousOn_const.mul (φ₂₄''_holo.continuousOn.comp (by fun_prop) fun t ht => by
      change 0 < (I * (t : ℂ)).im
      simpa using lt_of_lt_of_le zero_lt_one ht)
  have hbound : ∀ t : ℝ, 1 ≤ t → ‖I * φ₂₄'' (I * t)‖ ≤ C₀ := fun t ht => by
    have him : (I * (t : ℂ)).im = t := by simp
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (hC₀b _ (by rw [him]; linarith)).trans ?_
    exact mul_le_of_le_one_right hC₀.le (Real.exp_le_one_iff.2 (by
      rw [him]; nlinarith [Real.pi_pos]))
  have h : I₂₄₆'C = fun u : ℂ =>
      2 * ∫ t in Ici (1 : ℝ), (I * φ₂₄'' (I * t)) * cexp (u * (-(π : ℂ) * (t : ℂ))) :=
    funext fun u => by
      simp only [I₂₄₆'C]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      rw [show u * (-(π : ℂ) * t) = -π * u * t by ring]
  rw [h]
  exact (differentiableOn_integral_Ici_one_mul_exp hcont hbound).const_mul 2

/-- `aPrimeC₂₄` is analytic at every point of the right half-plane
$\{u \in \mathbb{C} : \operatorname{Re} u > 0\}$. -/
public lemma aPrimeC₂₄_analyticOnNhd : AnalyticOnNhd ℂ aPrimeC₂₄ rightHalfPlane :=
  ((((((I₂₄₁'C_differentiable.fun_add I₂₄₂'C_differentiable).fun_add
    I₂₄₃'C_differentiable).fun_add I₂₄₄'C_differentiable).fun_add
    I₂₄₅'C_differentiable).differentiableOn.fun_add I₂₄₆'C_differentiableOn).congr
    fun _ _ => rfl).analyticOnNhd isOpen_rightHalfPlane

end

end MathlibExt.Geometry.SpherePacking.Dim24
