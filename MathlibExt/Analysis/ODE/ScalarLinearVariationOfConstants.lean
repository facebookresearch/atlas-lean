/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith

/-!
# Variation of constants for scalar linear equations with integrable coefficients

For a locally integrable coefficient `r` and a continuous forcing `g`, a continuous solution of
the scalar linear equation `x' = r(t) x + g(t)` in integral (Carathéodory) form,
`x(t) = x(0) + ∫₀ᵗ (r x + g)` for every `t`, is given by the variation-of-constants formula
`x(t) = e^{R(t)} (x(0) + ∫₀ᵗ e^{-R(s)} g(s) ds)`, where `R(t) = ∫₀ᵗ r`, and that formula is a
solution. The coefficient need not be continuous, as when it switches between values at given
times, so the equation holds only almost everywhere in differential form. When `r` and `g` are
continuous on an interval `[a, b]` containing `0`, the formula has derivative `r x + g` within
`[a, b]` at every point of it.

## Main definitions

* `scalarVariationOfConstants r g x₀`: the function `t ↦ e^{R(t)} (x₀ + ∫₀ᵗ e^{-R(s)} g(s) ds)`.

## Main results

* `scalarVariationOfConstants_integral_eq`: it solves the integral equation with `x(0) = x₀`.
* `eq_scalarVariationOfConstants`: every continuous solution of the integral equation is it.
* `hasDerivWithinAt_scalarVariationOfConstants`: for `r` and `g` continuous on an interval
  `[a, b]` containing `0`, it has derivative `r x + g` within `[a, b]` at every point there.
* `tendsto_integral_exp_neg_mul_sub_mul`: for `δ > 0` and a continuous forcing `h → L`,
  `∫_T^t e^{-δ (t - s)} h(s) ds → L / δ`.
* `tendsto_intervalIntegral_nat_add_one_of_tendsto`: for a continuous `f → L`,
  `∫_n^{n+1} f → L` over the natural numbers.
* `exists_ge_forall_le_of_tendsto_atBot`: a continuous function tending to `-∞` has record lows on
  `[0, t]` at arbitrarily late times `t`.

## Implementation notes

Both proofs use absolute continuity on compact intervals: `e^{± R}` is absolutely continuous as
`exp` is Lipschitz on the bounded image of `R`, and a product of absolutely continuous functions is
absolutely continuous. For uniqueness, `e^{-R} x - ∫₀ᵗ e^{-R} g` has derivative `0` almost
everywhere and is therefore constant (`AbsolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero`);
for existence, the fundamental theorem of calculus for absolutely continuous functions
(`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`) gives the integral equation.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MathlibExt.Analysis.ODE

/-- **Variation-of-constants solution of a scalar linear equation.** For a coefficient `r`, a
forcing `g` and an initial value `x₀`, the function
`t ↦ e^{R(t)} (x₀ + ∫₀ᵗ e^{-R(s)} g(s) ds)`, where `R(t) = ∫₀ᵗ r`.

Source: introduced here. -/
noncomputable def scalarVariationOfConstants (r g : ℝ → ℝ) (x₀ : ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, r s) *
    (x₀ + ∫ s in (0 : ℝ)..t, Real.exp (-∫ τ in (0 : ℝ)..s, r τ) * g s)

variable {r g : ℝ → ℝ}

-- A locally integrable function is integrable on every compact interval.
private theorem intervalIntegrable_of_locallyIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

-- The primitive of a locally integrable function is continuous.
private theorem continuous_primitive' (hr : LocallyIntegrable r volume) :
    Continuous fun t => ∫ s in (0 : ℝ)..t, r s :=
  intervalIntegral.continuous_primitive
    (fun a b => intervalIntegrable_of_locallyIntegrable hr a b) 0

-- `exp ∘ f` is absolutely continuous when `f` is.
private theorem absolutelyContinuousOnInterval_exp {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (f t)) a b := by
  obtain ⟨M, hM⟩ := hf.exists_bound
  have hlip : LipschitzOnWith ⟨Real.exp M, (Real.exp_pos M).le⟩ Real.exp (Icc (-M) M) := by
    refine (convex_Icc (-M) M).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ => Real.differentiableAt_exp) (fun x hx => ?_)
    rw [Real.deriv_exp]
    have h : (‖Real.exp x‖₊ : ℝ) ≤ Real.exp M := by
      rw [coe_nnNorm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
      exact Real.exp_le_exp.2 hx.2
    exact NNReal.coe_le_coe.1 h
  have hmaps : MapsTo f (uIcc a b) (Icc (-M) M) := fun t ht => by
    have := hM t ht
    rw [Real.norm_eq_abs] at this
    exact abs_le.1 this
  exact hlip.comp_absolutelyContinuousOnInterval hmaps hf

-- A primitive is absolutely continuous on every compact interval.
private theorem absolutelyContinuousOnInterval_primitive {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in (0 : ℝ)..t, f s) a b := by
  have h := (intervalIntegrable_of_locallyIntegrable hf (min a (min b 0)) (max a (max b 0))
    ).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp [uIcc])
  exact h.mono (uIcc_subset_uIcc (by simp [uIcc]) (by simp [uIcc]))

-- A constant plus a primitive is absolutely continuous on every compact interval.
private theorem absolutelyContinuousOnInterval_const_add_primitive {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => c + ∫ s in (0 : ℝ)..t, f s) a b := by
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  exact hc.add (absolutelyContinuousOnInterval_primitive hf a b)

-- The forcing term of the formula is continuously differentiable.
private theorem hasDerivAt_forcing (hr : LocallyIntegrable r volume) (hg : Continuous g)
    (t : ℝ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, Real.exp (-∫ τ in (0 : ℝ)..s, r τ) * g s)
      (Real.exp (-∫ τ in (0 : ℝ)..t, r τ) * g t) t := by
  have hcont : Continuous fun s => Real.exp (-∫ τ in (0 : ℝ)..s, r τ) * g s :=
    ((continuous_primitive' hr).neg.rexp).mul hg
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

-- `r * x` is locally integrable for a locally integrable `r` and a continuous `x`.
private theorem locallyIntegrable_mul_continuous (hr : LocallyIntegrable r volume) {x : ℝ → ℝ}
    (hx : Continuous x) : LocallyIntegrable (fun s => r s * x s) volume :=
  locallyIntegrable_iff.2 fun _K hK => (hr.integrableOn_isCompact hK).mul_continuousOn
    hx.continuousOn hK

/-- **The variation-of-constants solution is continuous.** Let `r` be a locally integrable and `g`
a continuous real function. Then for every `x₀`, the function
`t ↦ e^{R(t)} (x₀ + ∫₀ᵗ e^{-R(s)} g(s) ds)` (`scalarVariationOfConstants`), where
`R(t) = ∫₀ᵗ r`, is continuous.

Source: derived here. -/
theorem continuous_scalarVariationOfConstants (hr : LocallyIntegrable r volume)
    (hg : Continuous g) (x₀ : ℝ) : Continuous (scalarVariationOfConstants r g x₀) := by
  have hR := continuous_primitive' hr
  have hcont : Continuous fun s => Real.exp (-∫ τ in (0 : ℝ)..s, r τ) * g s :=
    (hR.neg.rexp).mul hg
  exact hR.rexp.mul (continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0))

/-- **The variation-of-constants formula solves the scalar linear equation.** Let `r` be a locally
integrable and `g` a continuous real function, and let `x₀` be real. Then
`x(t) = e^{R(t)} (x₀ + ∫₀ᵗ e^{-R(s)} g(s) ds)` (`scalarVariationOfConstants`), where
`R(t) = ∫₀ᵗ r`, satisfies `x(t) = x₀ + ∫₀ᵗ (r(s) x(s) + g(s)) ds` for every real `t`.

Source: derived here. -/
theorem scalarVariationOfConstants_integral_eq (hr : LocallyIntegrable r volume)
    (hg : Continuous g) (x₀ t : ℝ) :
    scalarVariationOfConstants r g x₀ t =
      x₀ + ∫ s in (0 : ℝ)..t, (r s * scalarVariationOfConstants r g x₀ s + g s) := by
  set X := scalarVariationOfConstants r g x₀ with hX
  set R : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, r s with hR
  set F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, Real.exp (-R s) * g s with hF
  have hXeq : X = fun t => Real.exp (R t) * (x₀ + F t) := rfl
  have hFloc : LocallyIntegrable (fun s => Real.exp (-R s) * g s) volume :=
    ((continuous_primitive' hr).neg.rexp.mul hg).locallyIntegrable
  -- absolute continuity on `[0, t]`
  have hac : AbsolutelyContinuousOnInterval X 0 t := by
    rw [hXeq]
    exact (absolutelyContinuousOnInterval_exp (absolutelyContinuousOnInterval_primitive hr 0 t)).mul
      (absolutelyContinuousOnInterval_const_add_primitive hFloc x₀ 0 t)
  -- the derivative almost everywhere
  have hderiv : ∀ᵐ s, HasDerivAt X (r s * X s + g s) s := by
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hr] with s hs
    have hRd : HasDerivAt R (r s) s := hs 0
    have hFd : HasDerivAt F (Real.exp (-R s) * g s) s := hasDerivAt_forcing hr hg s
    have h := hRd.exp.mul (hFd.const_add x₀)
    rw [hXeq]
    convert h using 1
    have : Real.exp (R s) * Real.exp (-R s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (-(g s)) * this
  have hX0 : X 0 = x₀ := by simp [hXeq, hR, hF]
  have hftc := hac.integral_deriv_eq_sub
  have hcongr : ∫ s in (0 : ℝ)..t, deriv X s = ∫ s in (0 : ℝ)..t, (r s * X s + g s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hderiv] with s hs _
    exact hs.deriv
  rw [← hcongr, hftc, hX0]
  ring

/-- **Continuous solutions of a scalar linear equation are given by variation of constants.** Let
`r` be a locally integrable and `g` a continuous real function, and let `x` be a continuous real
function with `x(t) = x(0) + ∫₀ᵗ (r(s) x(s) + g(s)) ds` for every real `t`. Then
`x(t) = e^{R(t)} (x(0) + ∫₀ᵗ e^{-R(s)} g(s) ds)` (`scalarVariationOfConstants`) for every real `t`,
where `R(t) = ∫₀ᵗ r`.

Source: derived here. -/
theorem eq_scalarVariationOfConstants (hr : LocallyIntegrable r volume) (hg : Continuous g)
    {x : ℝ → ℝ} (hx : Continuous x)
    (heq : ∀ t, x t = x 0 + ∫ s in (0 : ℝ)..t, (r s * x s + g s)) (t : ℝ) :
    x t = scalarVariationOfConstants r g (x 0) t := by
  set R : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, r s with hR
  set F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, Real.exp (-R s) * g s with hF
  set f : ℝ → ℝ := fun s => r s * x s + g s with hf
  have hfloc : LocallyIntegrable f volume :=
    (locallyIntegrable_mul_continuous hr hx).add hg.locallyIntegrable
  have hFloc : LocallyIntegrable (fun s => Real.exp (-R s) * g s) volume :=
    ((continuous_primitive' hr).neg.rexp.mul hg).locallyIntegrable
  have hxeq : x = fun t => x 0 + ∫ s in (0 : ℝ)..t, f s := funext heq
  set h : ℝ → ℝ := fun s => Real.exp (-R s) * x s - F s with hh
  have hac : AbsolutelyContinuousOnInterval h 0 t := by
    have hE : AbsolutelyContinuousOnInterval (fun s => Real.exp (-R s)) 0 t :=
      absolutelyContinuousOnInterval_exp (absolutelyContinuousOnInterval_primitive hr 0 t).neg
    have hxac : AbsolutelyContinuousOnInterval x 0 t := by
      rw [hxeq]
      exact absolutelyContinuousOnInterval_const_add_primitive hfloc (x 0) 0 t
    exact (hE.mul hxac).sub (absolutelyContinuousOnInterval_primitive hFloc 0 t)
  have hderiv : ∀ᵐ s, s ∈ uIcc 0 t → HasDerivAt h 0 s := by
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hr,
      _root_.LocallyIntegrable.ae_hasDerivAt_integral hfloc] with s hs1 hs2 _
    have hRd : HasDerivAt R (r s) s := hs1 0
    have hxd : HasDerivAt x (f s) s := by
      rw [hxeq]
      exact (hs2 0).const_add (x 0)
    have hFd : HasDerivAt F (Real.exp (-R s) * g s) s := hasDerivAt_forcing hr hg s
    have h1 : HasDerivAt h (Real.exp (-R s) * -r s * x s + Real.exp (-R s) * f s -
        Real.exp (-R s) * g s) s := (hRd.neg.exp.mul hxd).sub hFd
    convert h1 using 1
    simp only [hf]
    ring
  obtain ⟨C, hC⟩ := hac.const_of_ae_hasDerivAt_zero hderiv
  have hh0 : h 0 = x 0 := by simp [hh, hR, hF]
  have hht : h t = x 0 := by
    rw [hC t right_mem_uIcc, ← hC 0 left_mem_uIcc, hh0]
  have hexp : Real.exp (R t) * Real.exp (-R t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [hh] at hht
  simp only [scalarVariationOfConstants]
  change x t = Real.exp (R t) * (x 0 + F t)
  rw [← hht]
  linear_combination (-(x t)) * hexp

/-- **Variation of constants solves a scalar linear equation on an interval.** Let
$a \le 0 \le b$, let $r$ and $g$ be real functions continuous on $[a, b]$, let $x_0$ be real, and
let $R(t) = \int_0^t r(s)\,ds$. Then at every $t \in [a, b]$ the function
$x(t) = e^{R(t)} \big(x_0 + \int_0^t e^{-R(s)} g(s)\,ds\big)$ has derivative $r(t) x(t) + g(t)$
within $[a, b]$ (a one-sided derivative at an endpoint when $a < b$).

Source: derived here. -/
theorem hasDerivWithinAt_scalarVariationOfConstants {a b : ℝ} (h₀ : (0 : ℝ) ∈ Icc a b)
    (hr : ContinuousOn r (Icc a b)) (hg : ContinuousOn g (Icc a b)) (x₀ : ℝ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (scalarVariationOfConstants r g x₀)
      (r t * scalarVariationOfConstants r g x₀ t + g t) (Icc a b) t := by
  -- The fundamental theorem of calculus within `[a, b]`, for integrands continuous there.
  have ftc : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc a b) → ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun u => ∫ v in (0 : ℝ)..u, f v) (f s) (Icc a b) s := by
    intro f hf s hs
    have : Fact (s ∈ Icc a b) := ⟨hs⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hf.mono (uIcc_subset_Icc h₀ hs)).intervalIntegrable)
      (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hf s hs)
  have hR : ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun u => ∫ v in (0 : ℝ)..u, r v) (r s) (Icc a b) s := fun s hs =>
    ftc hr s hs
  have hRc : ContinuousOn (fun u => ∫ v in (0 : ℝ)..u, r v) (Icc a b) := fun s hs =>
    (hR s hs).continuousWithinAt
  have hk : ContinuousOn (fun s => Real.exp (-∫ v in (0 : ℝ)..s, r v) * g s) (Icc a b) :=
    hRc.neg.rexp.mul hg
  have hexp : Real.exp (∫ v in (0 : ℝ)..t, r v) * Real.exp (-∫ v in (0 : ℝ)..t, r v) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ((hR t ht).exp.mul ((ftc hk t ht).const_add x₀)).congr_deriv ?_
  simp only [scalarVariationOfConstants]
  linear_combination (g t) * hexp

-- The integral of the kernel `e^{-δ (t - s)}` over `[a, t]`, from main's integral over `[0, t]`.
private theorem integral_exp_neg_mul_sub_of_pos {δ : ℝ} (hδ : 0 < δ) (a t : ℝ) :
    ∫ s in a..t, Real.exp (-(δ * (t - s))) = (1 - Real.exp (-(δ * (t - a)))) / δ := by
  have h := intervalIntegral.integral_comp_sub_right (fun x => Real.exp (-δ * ((t - a) - x))) a
    (a := a) (b := t)
  simp only [sub_self] at h
  rw [MathlibExt.Biology.Biophysics.CompartmentKinetics.integral_exp_neg_mul_sub hδ.ne' (t - a)]
    at h
  rw [show (1 - Real.exp (-(δ * (t - a)))) / δ = (1 - Real.exp (-δ * (t - a))) / δ by ring_nf, ← h]
  exact intervalIntegral.integral_congr fun s _ => by ring_nf

/-- **Exponentially weighted integrals of a convergent function converge.** Let `δ > 0` and let
`h` be a
continuous real function with `h(s) → L` as `s → ∞`. Then for every real `T`,
`∫_T^t e^{-δ (t - s)} h(s) ds → L / δ` as `t → ∞`.

Source: derived here. -/
theorem tendsto_integral_exp_neg_mul_sub_mul {h : ℝ → ℝ} {δ L : ℝ} (hδ : 0 < δ)
    (hh : Continuous h) (hlim : Tendsto h atTop (𝓝 L)) (T : ℝ) :
    Tendsto (fun t => ∫ s in T..t, Real.exp (-(δ * (t - s))) * h s) atTop (𝓝 (L / δ)) := by
  have hker : Continuous fun p : ℝ × ℝ => Real.exp (-(δ * (p.1 - p.2))) := by fun_prop
  have hcont : ∀ t, Continuous fun s => Real.exp (-(δ * (t - s))) := fun t => by fun_prop
  have hexp0 : ∀ a, Tendsto (fun t => Real.exp (-(δ * (t - a)))) atTop (𝓝 0) := by
    intro a
    refine Real.tendsto_exp_atBot.comp ?_
    refine tendsto_neg_atTop_atBot.comp ?_
    have hsub : Tendsto (fun t : ℝ => t - a) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-a) tendsto_id).congr fun t => by
        simp [sub_eq_add_neg]
    exact hsub.const_mul_atTop hδ
  -- split off the limit `L`
  set D : ℝ → ℝ := fun t => ∫ s in T..t, Real.exp (-(δ * (t - s))) * (h s - L) with hD
  have hsplit : ∀ t, ∫ s in T..t, Real.exp (-(δ * (t - s))) * h s =
      L * ((1 - Real.exp (-(δ * (t - T)))) / δ) + D t := by
    intro t
    have e1 : ∫ s in T..t, Real.exp (-(δ * (t - s))) * h s = ∫ s in T..t,
        (L * Real.exp (-(δ * (t - s))) + Real.exp (-(δ * (t - s))) * (h s - L)) :=
      intervalIntegral.integral_congr fun s _ => by ring
    have hi1 : IntervalIntegrable (fun s => L * Real.exp (-(δ * (t - s)))) volume T t :=
      (show Continuous fun s => L * Real.exp (-(δ * (t - s))) by fun_prop).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s => Real.exp (-(δ * (t - s))) * (h s - L)) volume T t :=
      (show Continuous fun s => Real.exp (-(δ * (t - s))) * (h s - L) by fun_prop
        ).intervalIntegrable _ _
    rw [e1, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      integral_exp_neg_mul_sub_of_pos hδ]
  have hfirst : Tendsto (fun t => L * ((1 - Real.exp (-(δ * (t - T)))) / δ)) atTop
      (𝓝 (L / δ)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hexp0 T)).div_const δ |>.const_mul L
    rw [sub_zero, ← mul_div_assoc, mul_one] at this
    exact this
  -- the remainder tends to `0`
  have hD0 : Tendsto D atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.1 hlim) (ε * δ / 2) (by positivity)
    set T₂ := max T₁ T with hT₂
    set C₁ := ∫ s in T..T₂, Real.exp (-(δ * (T₂ - s))) * (h s - L)
    obtain ⟨T₃, hT₃⟩ := (Metric.tendsto_atTop.1 ((hexp0 T₂).mul_const C₁)) (ε / 2)
      (by positivity)
    refine ⟨max T₂ T₃, fun t ht => ?_⟩
    have htT₂ : T₂ ≤ t := le_trans (le_max_left _ _) ht
    have hint : ∀ a b, IntervalIntegrable (fun s => Real.exp (-(δ * (t - s))) * (h s - L))
        volume a b := fun a b => ((hcont t).mul (hh.sub continuous_const)).intervalIntegrable _ _
    have hD' : D t = Real.exp (-(δ * (t - T₂))) * C₁ +
        ∫ s in T₂..t, Real.exp (-(δ * (t - s))) * (h s - L) := by
      simp only [hD]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint T T₂) (hint T₂ t)]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
    have hsecond : |∫ s in T₂..t, Real.exp (-(δ * (t - s))) * (h s - L)| ≤ ε / 2 := by
      calc |∫ s in T₂..t, Real.exp (-(δ * (t - s))) * (h s - L)|
          ≤ ∫ s in T₂..t, |Real.exp (-(δ * (t - s))) * (h s - L)| :=
            intervalIntegral.abs_integral_le_integral_abs htT₂
        _ ≤ ∫ s in T₂..t, Real.exp (-(δ * (t - s))) * (ε * δ / 2) := by
            refine intervalIntegral.integral_mono_on htT₂
              ((((hcont t).mul (hh.sub continuous_const)).abs).intervalIntegrable _ _)
              (((hcont t).mul continuous_const).intervalIntegrable _ _) fun s hs => ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have := hT₁ s (le_trans (le_max_left _ _) hs.1)
            rw [Real.dist_eq] at this
            exact this.le
        _ = (ε * δ / 2) * ((1 - Real.exp (-(δ * (t - T₂)))) / δ) := by
            rw [intervalIntegral.integral_mul_const, integral_exp_neg_mul_sub_of_pos hδ, mul_comm]
        _ ≤ (ε * δ / 2) * (1 / δ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(δ * (t - T₂)))])
              hδ.le
        _ = ε / 2 := by field_simp
    have hfirst' : |Real.exp (-(δ * (t - T₂))) * C₁| < ε / 2 := by
      have := hT₃ t (le_trans (le_max_right _ _) ht)
      rwa [Real.dist_eq, zero_mul, sub_zero] at this
    rw [Real.dist_eq, sub_zero, hD']
    calc |Real.exp (-(δ * (t - T₂))) * C₁ +
          ∫ s in T₂..t, Real.exp (-(δ * (t - s))) * (h s - L)|
        ≤ |Real.exp (-(δ * (t - T₂))) * C₁| +
          |∫ s in T₂..t, Real.exp (-(δ * (t - s))) * (h s - L)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  have := hfirst.add hD0
  rw [add_zero] at this
  exact this.congr fun t => (hsplit t).symm

/-- **Integrals over unit intervals follow the limit.** For a continuous function `f : ℝ → ℝ`
with `f(t) → L` as `t → ∞`, the integrals `∫_n^{n+1} f(s) ds` tend to `L` as the natural number
`n` tends to infinity.

Source: derived here. -/
theorem tendsto_intervalIntegral_nat_add_one_of_tendsto {f : ℝ → ℝ} (hf : Continuous f) {L : ℝ}
    (h : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => ∫ s in (n : ℝ)..(n + 1), f s) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 h (ε / 2) (by positivity)
  refine ⟨⌈T⌉₊, fun n hn => ?_⟩
  have hnT : T ≤ n := le_trans (Nat.le_ceil T) (by exact_mod_cast hn)
  have hsub : (∫ s in (n : ℝ)..(n + 1), f s) - L = ∫ s in (n : ℝ)..(n + 1), (f s - L) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp
  rw [Real.dist_eq, hsub]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (n : ℝ)) (b := n + 1)
    (C := ε / 2) (f := fun s => f s - L) fun s hs => by
      have hs' : (n : ℝ) < s := by
        rw [Set.uIoc_of_le (by linarith)] at hs
        exact hs.1
      exact (hT s (by linarith)).le
  rw [Real.norm_eq_abs] at hb
  have : |(n : ℝ) + 1 - n| = 1 := by norm_num
  rw [this, mul_one] at hb
  linarith

/-- **Late record lows of a function tending to `-∞`.** Let `χ : ℝ → ℝ` be continuous with
`χ(t) → -∞` as `t → ∞`. Then for every real `K` there is a `t ≥ K` with `t ≥ 0` and
`χ(t) ≤ χ(s)` for every `s ∈ [0, t]`.

Source: derived here. -/
theorem exists_ge_forall_le_of_tendsto_atBot {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hlim : Tendsto χ atTop atBot) (K : ℝ) :
    ∃ t, K ≤ t ∧ 0 ≤ t ∧ ∀ s ∈ Icc 0 t, χ t ≤ χ s := by
  set K' := max K 0 with hK'
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.2 (le_max_right K 0) : (Icc 0 K').Nonempty) hχ.continuousOn
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (eventually_lt_atBot (χ m)))
  set T' := max T K' with hT'
  have hT'0 : 0 ≤ T' := le_trans (le_max_right K 0) (le_max_right _ _)
  obtain ⟨t, ht, hmint⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.2 hT'0 : (Icc 0 T').Nonempty) hχ.continuousOn
  have htlt : χ t < χ m := lt_of_le_of_lt (hmint ⟨hT'0, le_rfl⟩) (hT T' (le_max_left _ _))
  have htK : K' < t := by
    by_contra h
    push Not at h
    have := hmin ⟨ht.1, h⟩
    exact absurd this (not_le.2 htlt)
  exact ⟨t, le_trans (le_max_left _ _) htK.le, ht.1, fun s hs => hmint ⟨hs.1, le_trans hs.2 ht.2⟩⟩

end MathlibExt.Analysis.ODE
