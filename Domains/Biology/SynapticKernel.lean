/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.CompartmentKinetics.Absorption.Model
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Domains.Biology.Biophysics.Absorption.AUC

/-!
# Bi-exponential and alpha-function synaptic conductance kernels

For distinct positive rise and decay time constants, the two-stage synaptic
conductance filter has a unique closed-form bi-exponential impulse response with
an exact peak time; the confluent equal-time-constant limit is the alpha-function
kernel.

This module defines the synaptic filter input `synInput`, the bi-exponential
kernel `biexpKernel` with its peak time `biexpPeak`, and the alpha-function
kernel `alphaKernel`, and proves `synaptic_biexponential_alpha`: the
bi-exponential closed form with its differential equations, uniqueness, strict
positivity, total charge and unique maximum, and the alpha-function closed form
with its differential equations, uniqueness, total charge, peak value, unique
maximum and confluent limit.

Sources: P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001,
Ch. 5, §5.8, Eqs. (5.34)–(5.37)
(https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/); G. B. Ermentrout
and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer, 2010,
Ch. 7, §7.1 (https://doi.org/10.1007/978-0-387-87708-2).
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.SynapticKernel

/-- The synaptic filter input `u(t) = (A / τr) * exp (-t / τr)`. Defined for all real
inputs; the intended domain is `A > 0`, `τr > 0` and `t ≥ 0`. -/
noncomputable def synInput (A τr t : ℝ) : ℝ :=
  (A / τr) * Real.exp (-t / τr)

/-- The bi-exponential synaptic conductance kernel
`g(t) = A / (τd - τr) * (exp (-t / τd) - exp (-t / τr))` for distinct rise and
decay time constants. Defined for all real inputs (with `x / 0 = 0` it is `0`
when `τr = τd`); the intended domain is `A > 0`, `τr > 0`, `τd > 0`,
`τr ≠ τd` and `t ≥ 0`. -/
noncomputable def biexpKernel (A τr τd t : ℝ) : ℝ :=
  A / (τd - τr) * (Real.exp (-t / τd) - Real.exp (-t / τr))

/-- The alpha-function synaptic conductance kernel
`gα(t) = A / τ ^ 2 * t * exp (-t / τ)`. Defined for all real inputs; the
intended domain is `A > 0`, `τ > 0` and `t ≥ 0`. -/
noncomputable def alphaKernel (A τ t : ℝ) : ℝ :=
  A / τ ^ 2 * t * Real.exp (-t / τ)

/-- The bi-exponential peak time
`t_peak = τr * τd / (τd - τr) * log (τd / τr)`. Defined for all real inputs
(with `log 0 = 0` and `x / 0 = 0`); the intended domain is `τr > 0`, `τd > 0`
with `τr ≠ τd`. -/
noncomputable def biexpPeak (τr τd : ℝ) : ℝ :=
  τr * τd / (τd - τr) * Real.log (τd / τr)

/-- The synaptic input solves its decay equation. For `τr ≠ 0`, `synInput A τr`
has derivative `-(synInput A τr t) / τr` at every time `t`. -/
private theorem synInput_hasDerivAt (A τr t : ℝ) (hτr : τr ≠ 0) :
    HasDerivAt (synInput A τr) (-(synInput A τr t) / τr) t := by
  have hlin : HasDerivAt (fun t : ℝ => -t / τr) (-1 / τr) t :=
    (hasDerivAt_id' t).neg.div_const τr
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t / τr))
      (Real.exp (-t / τr) * (-1 / τr)) t := hlin.exp
  have hmul : HasDerivAt (synInput A τr)
      ((A / τr) * (Real.exp (-t / τr) * (-1 / τr))) t :=
    hexp.const_mul (A / τr)
  have hval : (A / τr) * (Real.exp (-t / τr) * (-1 / τr)) =
      -(synInput A τr t) / τr := by
    unfold synInput
    field_simp
  rwa [hval] at hmul

/-- The bi-exponential kernel solves the second-stage equation. For `τr ≠ 0`,
`τd ≠ 0` and `τr ≠ τd`, `biexpKernel A τr τd` has derivative
`(-(biexpKernel A τr τd t) + synInput A τr t) / τd` at every time `t`. -/
private theorem biexpKernel_hasDerivAt (A τr τd t : ℝ) (hτr : τr ≠ 0)
    (hτd : τd ≠ 0) (hne : τr ≠ τd) :
    HasDerivAt (biexpKernel A τr τd)
      ((-(biexpKernel A τr τd t) + synInput A τr t) / τd) t := by
  have hlin_d : HasDerivAt (fun t : ℝ => -t / τd) (-1 / τd) t :=
    (hasDerivAt_id' t).neg.div_const τd
  have hlin_r : HasDerivAt (fun t : ℝ => -t / τr) (-1 / τr) t :=
    (hasDerivAt_id' t).neg.div_const τr
  have hexp_d : HasDerivAt (fun t : ℝ => Real.exp (-t / τd))
      (Real.exp (-t / τd) * (-1 / τd)) t := hlin_d.exp
  have hexp_r : HasDerivAt (fun t : ℝ => Real.exp (-t / τr))
      (Real.exp (-t / τr) * (-1 / τr)) t := hlin_r.exp
  have hsub : HasDerivAt ((fun t : ℝ => Real.exp (-t / τd)) -
      (fun t : ℝ => Real.exp (-t / τr)))
      (Real.exp (-t / τd) * (-1 / τd) - Real.exp (-t / τr) * (-1 / τr)) t :=
    hexp_d.sub hexp_r
  have hmul : HasDerivAt (biexpKernel A τr τd)
      ((A / (τd - τr)) *
        (Real.exp (-t / τd) * (-1 / τd) - Real.exp (-t / τr) * (-1 / τr))) t :=
    hsub.const_mul (A / (τd - τr))
  have hsub0 : τd - τr ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hval : (A / (τd - τr)) *
        (Real.exp (-t / τd) * (-1 / τd) - Real.exp (-t / τr) * (-1 / τr)) =
      (-(biexpKernel A τr τd t) + synInput A τr t) / τd := by
    unfold biexpKernel
    unfold synInput
    field_simp
    ring
  rwa [hval] at hmul

/-- The alpha kernel solves the confluent second-stage equation. For `τ ≠ 0`,
`alphaKernel A τ` has derivative `(-(alphaKernel A τ t) + synInput A τ t) / τ`
at every time `t`. -/
private theorem alphaKernel_hasDerivAt (A τ t : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (alphaKernel A τ) ((-(alphaKernel A τ t) + synInput A τ t) / τ) t := by
  have hlin : HasDerivAt (fun t : ℝ => -t / τ) (-1 / τ) t :=
    (hasDerivAt_id' t).neg.div_const τ
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t / τ))
      (Real.exp (-t / τ) * (-1 / τ)) t := hlin.exp
  have hC : HasDerivAt (fun t : ℝ => (A / τ ^ 2) * t) ((A / τ ^ 2) * 1) t :=
    (hasDerivAt_id' t).const_mul (A / τ ^ 2)
  have hprod : HasDerivAt (alphaKernel A τ)
      ((A / τ ^ 2) * 1 * Real.exp (-t / τ) +
        (A / τ ^ 2) * t * (Real.exp (-t / τ) * (-1 / τ))) t :=
    hC.mul hexp
  have hval : (A / τ ^ 2) * 1 * Real.exp (-t / τ) +
        (A / τ ^ 2) * t * (Real.exp (-t / τ) * (-1 / τ)) =
      (-(alphaKernel A τ t) + synInput A τ t) / τ := by
    unfold alphaKernel
    unfold synInput
    field_simp
    ring
  rwa [hval] at hprod

/-- Uniqueness for the homogeneous relaxation equation on `[0, ∞)`. For `τ ≠ 0`,
if `x` has derivative `-(x t) / τ` at every `t ≥ 0` and `x 0 = 0`, then `x` vanishes
on `[0, ∞)`: the integrating factor `exp (s / τ) * x s` has derivative zero, hence is
both monotone and antitone on each `[0, t]`. -/
private theorem eq_zero_of_hasDerivAt_self {τ : ℝ} (hτ : τ ≠ 0) {x : ℝ → ℝ}
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (-(x t) / τ) t) (hx0 : x 0 = 0)
    (t : ℝ) (ht : 0 ≤ t) : x t = 0 := by
  have hE : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun s => Real.exp (s / τ) * x s) 0 s := by
    intro s hs
    have hlin : HasDerivAt (fun s : ℝ => s / τ) (1 / τ) s :=
      (hasDerivAt_id' s).div_const τ
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (s / τ)) (Real.exp (s / τ) / τ) s := by
      have hex := hlin.exp
      convert hex using 1
      ring
    have hprod := hexp.mul (hx s hs)
    convert hprod using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun s => Real.exp (s / τ) * x s) (Set.Icc 0 t) :=
    continuousOn_of_forall_continuousAt
      (fun s hs => (hE s (Set.mem_Icc.mp hs).1).continuousAt)
  have hdiff : DifferentiableOn ℝ (fun s => Real.exp (s / τ) * x s)
      (interior (Set.Icc 0 t)) := by
    rw [interior_Icc]
    intro s hs
    exact ((hE s (le_of_lt (Set.mem_Ioo.mp hs).1)).differentiableAt).differentiableWithinAt
  have hderiv0 : ∀ s ∈ interior (Set.Icc 0 t),
      deriv (fun s => Real.exp (s / τ) * x s) s = 0 := by
    intro s hs
    rw [interior_Icc] at hs
    exact (hE s (le_of_lt (Set.mem_Ioo.mp hs).1)).deriv
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff
    (fun s hs => le_of_eq (hderiv0 s hs).symm)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont hdiff
    (fun s hs => le_of_eq (hderiv0 s hs))
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht⟩
  have htmem : t ∈ Set.Icc 0 t := ⟨ht, le_rfl⟩
  have hEq : Real.exp (t / τ) * x t = Real.exp (0 / τ) * x 0 :=
    le_antisymm (hanti h0mem htmem ht) (hmono h0mem htmem ht)
  rw [hx0, mul_zero] at hEq
  exact (mul_eq_zero.mp hEq).resolve_left (Real.exp_ne_zero _)

/-- Strict positivity of the bi-exponential kernel. For `τr > 0`, `τd > 0`, `A > 0`
and `τr ≠ τd`, `biexpKernel A τr τd t > 0` for every `t > 0`: the slower exponential
dominates, and the amplitude has the sign of the difference. -/
private theorem biexpKernel_pos (A τr τd t : ℝ) (hτr : 0 < τr) (hτd : 0 < τd)
    (hA : 0 < A) (hne : τr ≠ τd) (ht : 0 < t) : 0 < biexpKernel A τr τd t := by
  unfold biexpKernel
  rcases lt_or_gt_of_ne hne with h | h
  · have hC : 0 < A / (τd - τr) := div_pos hA (sub_pos.mpr h)
    have hexp : Real.exp (-t / τr) < Real.exp (-t / τd) := by
      rw [Real.exp_lt_exp]
      have hdiv : t / τd < t / τr := div_lt_div_of_pos_left ht hτr h
      have e1 : -t / τr = -(t / τr) := by ring
      have e2 : -t / τd = -(t / τd) := by ring
      rw [e1, e2]
      linarith
    have hsub : 0 < Real.exp (-t / τd) - Real.exp (-t / τr) := sub_pos.mpr hexp
    exact mul_pos hC hsub
  · have hC : A / (τd - τr) < 0 := div_neg_of_pos_of_neg hA (sub_neg.mpr h)
    have hexp : Real.exp (-t / τd) < Real.exp (-t / τr) := by
      rw [Real.exp_lt_exp]
      have hdiv : t / τr < t / τd := div_lt_div_of_pos_left ht hτd h
      have e1 : -t / τr = -(t / τr) := by ring
      have e2 : -t / τd = -(t / τd) := by ring
      rw [e1, e2]
      linarith
    have hsub : Real.exp (-t / τd) - Real.exp (-t / τr) < 0 := sub_neg.mpr hexp
    exact mul_pos_of_neg_of_neg hC hsub

/-- Positivity of the bi-exponential peak time. For `τr > 0`, `τd > 0` and `τr ≠ τd`,
`biexpPeak τr τd > 0`: the prefactor and the logarithm are both positive for
`τr < τd` and both negative for `τd < τr`. -/
private theorem biexpPeak_pos (τr τd : ℝ) (hτr : 0 < τr) (hτd : 0 < τd)
    (hne : τr ≠ τd) : 0 < biexpPeak τr τd := by
  unfold biexpPeak
  rcases lt_or_gt_of_ne hne with h | h
  · have hC : 0 < τr * τd / (τd - τr) :=
      div_pos (mul_pos hτr hτd) (sub_pos.mpr h)
    have hlog : 0 < Real.log (τd / τr) := Real.log_pos ((one_lt_div hτr).mpr h)
    exact mul_pos hC hlog
  · have hC : τr * τd / (τd - τr) < 0 :=
      div_neg_of_pos_of_neg (mul_pos hτr hτd) (sub_neg.mpr h)
    have hlog : Real.log (τd / τr) < 0 :=
      Real.log_neg (div_pos hτd hτr) ((div_lt_one hτr).mpr h)
    exact mul_pos_of_neg_of_neg hC hlog

/-- The peak equation. For `τr > 0`, `τd > 0` and `τr ≠ τd`, the affine function
whose zero locates the critical point vanishes at `biexpPeak τr τd`. -/
private theorem biexpPeak_eq (τr τd : ℝ) (hτr : 0 < τr) (hτd : 0 < τd)
    (hne : τr ≠ τd) :
    (1 / τd - 1 / τr) * biexpPeak τr τd + (Real.log τd - Real.log τr) = 0 := by
  have hτrne : τr ≠ 0 := hτr.ne'
  have hτdne : τd ≠ 0 := hτd.ne'
  have hsub : τd - τr ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  unfold biexpPeak
  rw [Real.log_div hτdne hτrne]
  field_simp
  ring

/-- The log-difference bridge. For `τr > 0`, `τd > 0` and `τr ≠ τd`, the difference
of the logs of the cross-multiplied exponentials is the affine function
`(1 / τd - 1 / τr) * (t - biexpPeak τr τd)`, by the peak equation. -/
private theorem biexp_log_sub (τr τd t : ℝ) (hτr : 0 < τr) (hτd : 0 < τd)
    (hne : τr ≠ τd) :
    Real.log (Real.exp (-t / τr) * τd) - Real.log (Real.exp (-t / τd) * τr) =
      (1 / τd - 1 / τr) * (t - biexpPeak τr τd) := by
  have eEr : Real.log (Real.exp (-t / τr) * τd) = -t / τr + Real.log τd := by
    rw [Real.log_mul (Real.exp_ne_zero _) hτd.ne', Real.log_exp]
  have eEd : Real.log (Real.exp (-t / τd) * τr) = -t / τd + Real.log τr := by
    rw [Real.log_mul (Real.exp_ne_zero _) hτr.ne', Real.log_exp]
  rw [eEr, eEd]
  have h0 := biexpPeak_eq τr τd hτr hτd hne
  linear_combination h0

/-- The bi-exponential derivative in factored form. For `τr ≠ 0`, `τd ≠ 0` and
`τr ≠ τd`, `deriv` of the kernel at `t` is the amplitude times the difference of the
scaled exponentials. -/
private theorem biexp_deriv_eq (A τr τd t : ℝ) (hτr : τr ≠ 0) (hτd : τd ≠ 0)
    (hne : τr ≠ τd) :
    deriv (biexpKernel A τr τd) t =
      (A / (τd - τr)) * (Real.exp (-t / τr) / τr - Real.exp (-t / τd) / τd) := by
  have hsub : τd - τr ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [(biexpKernel_hasDerivAt A τr τd t hτr hτd hne).deriv]
  unfold biexpKernel
  unfold synInput
  field_simp
  ring

/-- Cross-multiplied form of the scaled-exponential difference. For `τr ≠ 0` and
`τd ≠ 0`, the difference `exp (-t / τr) / τr - exp (-t / τd) / τd` over the common
denominator `τr * τd`. -/
private theorem biexp_scaled_sub_eq (τr τd t : ℝ) (hτr : τr ≠ 0) (hτd : τd ≠ 0) :
    Real.exp (-t / τr) / τr - Real.exp (-t / τd) / τd =
      (Real.exp (-t / τr) * τd - Real.exp (-t / τd) * τr) / (τr * τd) := by
  field_simp

/-- The bi-exponential derivative is positive before the peak. For `τr > 0`, `τd > 0`,
`A > 0` and `τr ≠ τd`, `deriv` of the kernel at `t` is positive for `t` below
`biexpPeak τr τd`: the log-difference bridge gives the sign of the scaled-exponential
difference, and the amplitude has the same sign. -/
private theorem biexp_deriv_pos_of_lt (A τr τd t : ℝ) (hτr : 0 < τr) (hτd : 0 < τd)
    (hA : 0 < A) (hne : τr ≠ τd) (hlt : t < biexpPeak τr τd) :
    0 < deriv (biexpKernel A τr τd) t := by
  have hτrne : τr ≠ 0 := hτr.ne'
  have hτdne : τd ≠ 0 := hτd.ne'
  rw [biexp_deriv_eq A τr τd t hτrne hτdne hne]
  have hEd : 0 < Real.exp (-t / τd) * τr := mul_pos (Real.exp_pos _) hτr
  have hEr : 0 < Real.exp (-t / τr) * τd := mul_pos (Real.exp_pos _) hτd
  rcases lt_or_gt_of_ne hne with hcase | hcase
  · have hC : 0 < A / (τd - τr) := div_pos hA (sub_pos.mpr hcase)
    have hm : (1 : ℝ) / τd - 1 / τr < 0 := by
      have hdiv : (1 : ℝ) / τd < 1 / τr := div_lt_div_of_pos_left one_pos hτr hcase
      linarith
    have hts : t - biexpPeak τr τd < 0 := sub_neg.mpr hlt
    have hlogd : 0 < (1 / τd - 1 / τr) * (t - biexpPeak τr τd) :=
      mul_pos_of_neg_of_neg hm hts
    rw [← biexp_log_sub τr τd t hτr hτd hne] at hlogd
    have hlt' : Real.log (Real.exp (-t / τd) * τr) <
        Real.log (Real.exp (-t / τr) * τd) := by
      linarith
    have hmul := (Real.log_lt_log_iff hEd hEr).mp hlt'
    have hD : 0 < Real.exp (-t / τr) / τr - Real.exp (-t / τd) / τd := by
      rw [biexp_scaled_sub_eq τr τd t hτrne hτdne]
      exact div_pos (sub_pos.mpr hmul) (mul_pos hτr hτd)
    exact mul_pos hC hD
  · have hC : A / (τd - τr) < 0 := div_neg_of_pos_of_neg hA (sub_neg.mpr hcase)
    have hm : 0 < (1 : ℝ) / τd - 1 / τr := by
      have hdiv : (1 : ℝ) / τr < 1 / τd := div_lt_div_of_pos_left one_pos hτd hcase
      linarith
    have hts : t - biexpPeak τr τd < 0 := sub_neg.mpr hlt
    have hlogd : (1 / τd - 1 / τr) * (t - biexpPeak τr τd) < 0 :=
      mul_neg_of_pos_of_neg hm hts
    rw [← biexp_log_sub τr τd t hτr hτd hne] at hlogd
    have hlt' : Real.log (Real.exp (-t / τr) * τd) <
        Real.log (Real.exp (-t / τd) * τr) := by
      linarith
    have hmul := (Real.log_lt_log_iff hEr hEd).mp hlt'
    have hD : Real.exp (-t / τr) / τr - Real.exp (-t / τd) / τd < 0 := by
      have hpos : 0 < Real.exp (-t / τd) / τd - Real.exp (-t / τr) / τr := by
        have heq : Real.exp (-t / τd) / τd - Real.exp (-t / τr) / τr =
            (Real.exp (-t / τd) * τr - Real.exp (-t / τr) * τd) / (τr * τd) := by
          field_simp
        rw [heq]
        exact div_pos (sub_pos.mpr hmul) (mul_pos hτr hτd)
      linarith
    exact mul_pos_of_neg_of_neg hC hD

/-- The bi-exponential derivative is negative after the peak. For `τr > 0`, `τd > 0`,
`A > 0` and `τr ≠ τd`, `deriv` of the kernel at `t` is negative for `t` above
`biexpPeak τr τd`, by the same sign analysis with the affine factor negated. -/
private theorem biexp_deriv_neg_of_gt (A τr τd t : ℝ) (hτr : 0 < τr) (hτd : 0 < τd)
    (hA : 0 < A) (hne : τr ≠ τd) (hgt : biexpPeak τr τd < t) :
    deriv (biexpKernel A τr τd) t < 0 := by
  have hτrne : τr ≠ 0 := hτr.ne'
  have hτdne : τd ≠ 0 := hτd.ne'
  rw [biexp_deriv_eq A τr τd t hτrne hτdne hne]
  have hEd : 0 < Real.exp (-t / τd) * τr := mul_pos (Real.exp_pos _) hτr
  have hEr : 0 < Real.exp (-t / τr) * τd := mul_pos (Real.exp_pos _) hτd
  rcases lt_or_gt_of_ne hne with hcase | hcase
  · have hC : 0 < A / (τd - τr) := div_pos hA (sub_pos.mpr hcase)
    have hm : (1 : ℝ) / τd - 1 / τr < 0 := by
      have hdiv : (1 : ℝ) / τd < 1 / τr := div_lt_div_of_pos_left one_pos hτr hcase
      linarith
    have hts : 0 < t - biexpPeak τr τd := sub_pos.mpr hgt
    have hlogd : (1 / τd - 1 / τr) * (t - biexpPeak τr τd) < 0 :=
      mul_neg_of_neg_of_pos hm hts
    rw [← biexp_log_sub τr τd t hτr hτd hne] at hlogd
    have hlt' : Real.log (Real.exp (-t / τr) * τd) <
        Real.log (Real.exp (-t / τd) * τr) := by
      linarith
    have hmul := (Real.log_lt_log_iff hEr hEd).mp hlt'
    have hD : Real.exp (-t / τr) / τr - Real.exp (-t / τd) / τd < 0 := by
      have hpos : 0 < Real.exp (-t / τd) / τd - Real.exp (-t / τr) / τr := by
        have heq : Real.exp (-t / τd) / τd - Real.exp (-t / τr) / τr =
            (Real.exp (-t / τd) * τr - Real.exp (-t / τr) * τd) / (τr * τd) := by
          field_simp
        rw [heq]
        exact div_pos (sub_pos.mpr hmul) (mul_pos hτr hτd)
      linarith
    exact mul_neg_of_pos_of_neg hC hD
  · have hC : A / (τd - τr) < 0 := div_neg_of_pos_of_neg hA (sub_neg.mpr hcase)
    have hm : 0 < (1 : ℝ) / τd - 1 / τr := by
      have hdiv : (1 : ℝ) / τr < 1 / τd := div_lt_div_of_pos_left one_pos hτd hcase
      linarith
    have hts : 0 < t - biexpPeak τr τd := sub_pos.mpr hgt
    have hlogd : 0 < (1 / τd - 1 / τr) * (t - biexpPeak τr τd) := mul_pos hm hts
    rw [← biexp_log_sub τr τd t hτr hτd hne] at hlogd
    have hlt' : Real.log (Real.exp (-t / τd) * τr) <
        Real.log (Real.exp (-t / τr) * τd) := by
      linarith
    have hmul := (Real.log_lt_log_iff hEd hEr).mp hlt'
    have hD : 0 < Real.exp (-t / τr) / τr - Real.exp (-t / τd) / τd := by
      rw [biexp_scaled_sub_eq τr τd t hτrne hτdne]
      exact div_pos (sub_pos.mpr hmul) (mul_pos hτr hτd)
    exact mul_neg_of_neg_of_pos hC hD

/-- The bi-exponential kernel is strictly increasing up to the peak. For `τr > 0`,
`τd > 0`, `A > 0` and `τr ≠ τd`, the kernel is strictly monotone on
`Set.Ioc 0 (biexpPeak τr τd)`, since its derivative is positive there. -/
private theorem biexp_strictMonoOn_Ioc (A τr τd : ℝ) (hτr : 0 < τr) (hτd : 0 < τd)
    (hA : 0 < A) (hne : τr ≠ τd) :
    StrictMonoOn (biexpKernel A τr τd) (Set.Ioc 0 (biexpPeak τr τd)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 (biexpPeak τr τd))
  · exact continuousOn_of_forall_continuousAt (fun x _ =>
      (biexpKernel_hasDerivAt A τr τd x hτr.ne' hτd.ne' hne).continuousAt)
  · rw [interior_Ioc]
    intro x hx
    exact biexp_deriv_pos_of_lt A τr τd x hτr hτd hA hne (Set.mem_Ioo.mp hx).2

/-- The bi-exponential kernel is strictly decreasing after the peak. For `τr > 0`,
`τd > 0`, `A > 0` and `τr ≠ τd`, the kernel is strictly antitone on
`Set.Ici (biexpPeak τr τd)`, since its derivative is negative there. -/
private theorem biexp_strictAntiOn_Ici (A τr τd : ℝ) (hτr : 0 < τr) (hτd : 0 < τd)
    (hA : 0 < A) (hne : τr ≠ τd) :
    StrictAntiOn (biexpKernel A τr τd) (Set.Ici (biexpPeak τr τd)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (biexpPeak τr τd))
  · exact continuousOn_of_forall_continuousAt (fun x _ =>
      (biexpKernel_hasDerivAt A τr τd x hτr.ne' hτd.ne' hne).continuousAt)
  · rw [interior_Ici]
    intro x hx
    exact biexp_deriv_neg_of_gt A τr τd x hτr hτd hA hne (Set.mem_Ioi.mp hx)

/-- The alpha derivative in factored form. For `τ > 0`, `deriv` of `alphaKernel A τ`
at `t` is the positive factor `A * exp (-t / τ) / τ ^ 2` times `1 - t / τ`. -/
private theorem alpha_deriv_eq (A τ t : ℝ) (hτ : 0 < τ) :
    deriv (alphaKernel A τ) t =
      (A * Real.exp (-t / τ) / τ ^ 2) * (1 - t / τ) := by
  have hτne : τ ≠ 0 := hτ.ne'
  rw [(alphaKernel_hasDerivAt A τ t hτne).deriv]
  unfold alphaKernel
  unfold synInput
  field_simp
  ring

/-- The alpha derivative is positive before `τ`. For `A > 0` and `τ > 0`, `deriv` of
the alpha kernel at `t` is positive for `t < τ`. -/
private theorem alpha_deriv_pos_of_lt (A τ t : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hlt : t < τ) : 0 < deriv (alphaKernel A τ) t := by
  rw [alpha_deriv_eq A τ t hτ]
  have hC : 0 < A * Real.exp (-t / τ) / τ ^ 2 :=
    div_pos (mul_pos hA (Real.exp_pos _)) (pow_pos hτ 2)
  have h1 : 0 < 1 - t / τ := sub_pos.mpr ((div_lt_one hτ).mpr hlt)
  exact mul_pos hC h1

/-- The alpha derivative is negative after `τ`. For `A > 0` and `τ > 0`, `deriv` of
the alpha kernel at `t` is negative for `τ < t`. -/
private theorem alpha_deriv_neg_of_gt (A τ t : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hgt : τ < t) : deriv (alphaKernel A τ) t < 0 := by
  rw [alpha_deriv_eq A τ t hτ]
  have hC : 0 < A * Real.exp (-t / τ) / τ ^ 2 :=
    div_pos (mul_pos hA (Real.exp_pos _)) (pow_pos hτ 2)
  have h1 : 1 - t / τ < 0 := sub_neg.mpr ((one_lt_div hτ).mpr hgt)
  exact mul_neg_of_pos_of_neg hC h1

/-- The alpha kernel is strictly increasing up to `τ`. For `A > 0` and `τ > 0`, the
kernel is strictly monotone on `Set.Icc 0 τ`, since its derivative is positive
there. -/
private theorem alpha_strictMonoOn_Icc (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ) :
    StrictMonoOn (alphaKernel A τ) (Set.Icc 0 τ) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 τ)
  · exact continuousOn_of_forall_continuousAt (fun x _ =>
      (alphaKernel_hasDerivAt A τ x hτ.ne').continuousAt)
  · rw [interior_Icc]
    intro x hx
    exact alpha_deriv_pos_of_lt A τ x hA hτ (Set.mem_Ioo.mp hx).2

/-- The alpha kernel is strictly decreasing after `τ`. For `A > 0` and `τ > 0`, the
kernel is strictly antitone on `Set.Ici τ`, since its derivative is negative
there. -/
private theorem alpha_strictAntiOn_Ici (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ) :
    StrictAntiOn (alphaKernel A τ) (Set.Ici τ) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici τ)
  · exact continuousOn_of_forall_continuousAt (fun x _ =>
      (alphaKernel_hasDerivAt A τ x hτ.ne').continuousAt)
  · rw [interior_Ici]
    intro x hx
    exact alpha_deriv_neg_of_gt A τ x hA hτ (Set.mem_Ioi.mp hx)

/-- The bi-exponential kernel is the distinct-rate central amount. For `τr > 0`,
`τd > 0` and `τr ≠ τd`, `biexpKernel A τr τd t` equals `centralAmount` with
bioavailability `1`, dose `A / τd`, absorption rate `1 / τr` and elimination rate
`1 / τd`. -/
private theorem biexpKernel_eq_centralAmount (A τr τd t : ℝ) (hτr : 0 < τr)
    (hτd : 0 < τd) (hne : τr ≠ τd) :
    biexpKernel A τr τd t =
      MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.centralAmount
        1 (A / τd) (1 / τr) (1 / τd) t := by
  have hτrne : τr ≠ 0 := hτr.ne'
  have hτdne : τd ≠ 0 := hτd.ne'
  have hsub : τd - τr ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hdiv : (1 : ℝ) / τr ≠ 1 / τd := by
    intro hcon
    apply hne
    have h := (div_eq_div_iff hτrne hτdne).mp hcon
    linarith
  have hsub' : (1 : ℝ) / τr - 1 / τd ≠ 0 := sub_ne_zero.mpr hdiv
  have e1 : (-(1 / τd) * t) = -t / τd := by ring
  have e2 : (-(1 / τr) * t) = -t / τr := by ring
  unfold biexpKernel
  unfold MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.centralAmount
  rw [e1, e2]
  field_simp

/-- The alpha kernel is the equal-rate central amount. For `τ > 0`,
`alphaKernel A τ t` equals `centralAmountEqual` with bioavailability `1`, dose `A / τ`
and rate `1 / τ`. -/
private theorem alphaKernel_eq_centralAmountEqual (A τ t : ℝ) (hτ : 0 < τ) :
    alphaKernel A τ t =
      MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.centralAmountEqual
        1 (A / τ) (1 / τ) t := by
  have hτne : τ ≠ 0 := hτ.ne'
  have e : (-(1 / τ) * t) = -t / τ := by ring
  unfold alphaKernel
  unfold MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.centralAmountEqual
  rw [e]
  field_simp

/-- **Bi-exponential and alpha-function synaptic conductance kernels.** Let `τr > 0`
and `τd > 0` be rise and decay time constants and `A > 0`. For the causal linear
second-order synaptic filter `τr * u' = -u`, `u(0) = A / τr`, `τd * g' = -g + u`,
`g(0) = 0` on `[0, ∞)`: if `τr ≠ τd` the unique solution is the bi-exponential
kernel `biexpKernel`, strictly positive on `(0, ∞)`, with total charge `A` and
unique global maximum at `biexpPeak`; the confluent limit and the direct solution
at `τr = τd = τ` is the alpha function `alphaKernel`, with total charge `A` and
unique maximum `A / (e * τ)` at `τ`.

Sources: P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001,
Ch. 5, §5.8, Eqs. (5.34)–(5.37)
(https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/); G. B. Ermentrout
and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer, 2010,
Ch. 7, §7.1 (https://doi.org/10.1007/978-0-387-87708-2). -/
public theorem synaptic_biexponential_alpha :
  (∀ (τr τd A : ℝ) (hτr : 0 < τr) (hτd : 0 < τd) (hA : 0 < A) (hne : τr ≠ τd),
    (∀ t : ℝ, biexpKernel A τr τd t =
      MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.centralAmount
        1 (A / τd) (1 / τr) (1 / τd) t) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt (synInput A τr) (-(synInput A τr t) / τr) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (biexpKernel A τr τd) ((-(biexpKernel A τr τd t) + synInput A τr t) / τd) t) ∧
    (synInput A τr 0 = A / τr) ∧
    (biexpKernel A τr τd 0 = 0) ∧
    (∀ (u g : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → HasDerivAt u (-(u t) / τr) t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt g ((-(g t) + u t) / τd) t) →
      u 0 = A / τr → g 0 = 0 →
      ∀ t : ℝ, 0 ≤ t → g t = biexpKernel A τr τd t) ∧
    (∀ t : ℝ, 0 < t → 0 < biexpKernel A τr τd t) ∧
    MeasureTheory.IntegrableOn (biexpKernel A τr τd) (Set.Ici 0) ∧
    (∫ t in Set.Ici 0, biexpKernel A τr τd t = A) ∧
    (0 < biexpPeak τr τd) ∧
    (∀ t : ℝ, 0 < t → biexpKernel A τr τd t ≤ biexpKernel A τr τd (biexpPeak τr τd)) ∧
    (∀ t : ℝ, 0 < t →
      biexpKernel A τr τd t = biexpKernel A τr τd (biexpPeak τr τd) → t = biexpPeak τr τd)) ∧
  (∀ (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ),
    (∀ t : ℝ, alphaKernel A τ t =
      MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.centralAmountEqual
        1 (A / τ) (1 / τ) t) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt (synInput A τ) (-(synInput A τ t) / τ) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (alphaKernel A τ) ((-(alphaKernel A τ t) + synInput A τ t) / τ) t) ∧
    (synInput A τ 0 = A / τ) ∧
    (alphaKernel A τ 0 = 0) ∧
    (∀ (u g : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → HasDerivAt u (-(u t) / τ) t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt g ((-(g t) + u t) / τ) t) →
      u 0 = A / τ → g 0 = 0 →
      ∀ t : ℝ, 0 ≤ t → g t = alphaKernel A τ t) ∧
    MeasureTheory.IntegrableOn (alphaKernel A τ) (Set.Ici 0) ∧
    (∫ t in Set.Ici 0, alphaKernel A τ t = A) ∧
    (alphaKernel A τ τ = A / (Real.exp 1 * τ)) ∧
    (∀ t : ℝ, 0 ≤ t → alphaKernel A τ t ≤ alphaKernel A τ τ) ∧
    (∀ t : ℝ, 0 ≤ t → alphaKernel A τ t = alphaKernel A τ τ → t = τ) ∧
    (∀ t : ℝ, 0 ≤ t →
      Filter.Tendsto (fun s => biexpKernel A s τ t) (nhdsWithin τ {s | s ≠ τ})
        (nhds (alphaKernel A τ t)))) := by
  refine ⟨?_, ?_⟩
  · intro τr τd A hτr hτd hA hne
    have hτrne : τr ≠ 0 := hτr.ne'
    have hτdne : τd ≠ 0 := hτd.ne'
    have hsyn0 : synInput A τr 0 = A / τr := by
      unfold synInput
      simp
    have hker0 : biexpKernel A τr τd 0 = 0 := by
      unfold biexpKernel
      simp
    have hka : 0 < (1 : ℝ) / τr := one_div_pos.mpr hτr
    have hk : 0 < (1 : ℝ) / τd := one_div_pos.mpr hτd
    have hdiv : (1 : ℝ) / τr ≠ 1 / τd := by
      intro hcon
      apply hne
      have h := (div_eq_div_iff hτrne hτdne).mp hcon
      linarith
    have hpeak : 0 < biexpPeak τr τd := biexpPeak_pos τr τd hτr hτd hne
    have hmono := biexp_strictMonoOn_Ioc A τr τd hτr hτd hA hne
    have hanti := biexp_strictAntiOn_Ici A τr τd hτr hτd hA hne
    have hunfold : (fun t : ℝ =>
        MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.centralAmount
          1 (A / τd) (1 / τr) (1 / τd) t) = (fun t : ℝ => 1 * (A / τd) * (1 / τr) *
        (Real.exp (-(1 / τd) * t) - Real.exp (-(1 / τr) * t)) / ((1 / τr) - (1 / τd))) := rfl
    have hfun : biexpKernel A τr τd = (fun t : ℝ => 1 * (A / τd) * (1 / τr) *
        (Real.exp (-(1 / τd) * t) - Real.exp (-(1 / τr) * t)) / ((1 / τr) - (1 / τd))) :=
      (funext fun t => biexpKernel_eq_centralAmount A τr τd t hτr hτd hne).trans hunfold
    have hfun2 : (fun t : ℝ => biexpKernel A τr τd t) = (fun t : ℝ => 1 * (A / τd) *
        (1 / τr) * (Real.exp (-(1 / τd) * t) - Real.exp (-(1 / τr) * t)) /
        ((1 / τr) - (1 / τd))) :=
      (funext fun t => biexpKernel_eq_centralAmount A τr τd t hτr hτd hne).trans hunfold
    obtain ⟨hInt, hVal⟩ :=
      MathlibExt.Biology.Biophysics.Absorption.AUC.auc_distinct_amount
        (F := 1) (D := A / τd) (ka := 1 / τr) (k := 1 / τd) hka hk hdiv
    have hAve : (1 : ℝ) * (A / τd) / (1 / τd) = A := by
      field_simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun t => biexpKernel_eq_centralAmount A τr τd t hτr hτd hne
    · exact fun t _ => synInput_hasDerivAt A τr t hτrne
    · exact fun t _ => biexpKernel_hasDerivAt A τr τd t hτrne hτdne hne
    · exact hsyn0
    · exact hker0
    · intro u g hu hg hu0 hg0 t ht
      have hu_eq : ∀ s : ℝ, 0 ≤ s → u s = synInput A τr s := by
        have hx : ∀ s : ℝ, 0 ≤ s →
            HasDerivAt (u - synInput A τr) (-((u - synInput A τr) s) / τr) s := by
          intro s hs
          have h := (hu s hs).sub (synInput_hasDerivAt A τr s hτrne)
          convert h using 1
          simp only [Pi.sub_apply]
          ring
        have hx0 : (u - synInput A τr) 0 = 0 := by simp [Pi.sub_apply, hu0, hsyn0]
        have hz := eq_zero_of_hasDerivAt_self hτrne hx hx0
        intro s hs
        simpa [Pi.sub_apply, sub_eq_zero] using hz s hs
      have hg_eq : ∀ s : ℝ, 0 ≤ s → g s = biexpKernel A τr τd s := by
        have hx : ∀ s : ℝ, 0 ≤ s → HasDerivAt (g - biexpKernel A τr τd)
            (-((g - biexpKernel A τr τd) s) / τd) s := by
          intro s hs
          have h := (hg s hs).sub (biexpKernel_hasDerivAt A τr τd s hτrne hτdne hne)
          convert h using 1
          rw [hu_eq s hs]
          simp only [Pi.sub_apply]
          ring
        have hx0 : (g - biexpKernel A τr τd) 0 = 0 := by simp [Pi.sub_apply, hg0, hker0]
        have hz := eq_zero_of_hasDerivAt_self hτdne hx hx0
        intro s hs
        simpa [Pi.sub_apply, sub_eq_zero] using hz s hs
      exact hg_eq t ht
    · exact fun t ht => biexpKernel_pos A τr τd t hτr hτd hA hne ht
    · rwa [hfun]
    · rw [hfun2]
      exact hVal.trans hAve
    · exact hpeak
    · intro t ht
      rcases lt_or_ge t (biexpPeak τr τd) with h | h
      · have htmem : t ∈ Set.Ioc 0 (biexpPeak τr τd) := ⟨ht, le_of_lt h⟩
        have hpmem : biexpPeak τr τd ∈ Set.Ioc 0 (biexpPeak τr τd) := ⟨hpeak, le_rfl⟩
        exact (hmono.le_iff_le htmem hpmem).mpr (le_of_lt h)
      · rcases eq_or_lt_of_le h with h' | h'
        · rw [← h']
        · have htmem : t ∈ Set.Ici (biexpPeak τr τd) := le_of_lt h'
          have hpmem : biexpPeak τr τd ∈ Set.Ici (biexpPeak τr τd) := le_rfl
          exact le_of_lt (hanti hpmem htmem h')
    · intro t ht heq
      rcases lt_trichotomy t (biexpPeak τr τd) with h | h | h
      · have htmem : t ∈ Set.Ioc 0 (biexpPeak τr τd) := ⟨ht, le_of_lt h⟩
        have hpmem : biexpPeak τr τd ∈ Set.Ioc 0 (biexpPeak τr τd) := ⟨hpeak, le_rfl⟩
        have hlt := hmono htmem hpmem h
        rw [heq] at hlt
        exact absurd hlt (lt_irrefl _)
      · exact h
      · have htmem : t ∈ Set.Ici (biexpPeak τr τd) := le_of_lt h
        have hpmem : biexpPeak τr τd ∈ Set.Ici (biexpPeak τr τd) := le_rfl
        have hlt := hanti hpmem htmem h
        rw [heq] at hlt
        exact absurd hlt (lt_irrefl _)
  · intro A τ hA hτ
    have hτne : τ ≠ 0 := hτ.ne'
    have hsyn0 : synInput A τ 0 = A / τ := by
      unfold synInput
      simp
    have hker0 : alphaKernel A τ 0 = 0 := by
      unfold alphaKernel
      simp
    have hka : 0 < (1 : ℝ) / τ := one_div_pos.mpr hτ
    have hunfold : (fun t : ℝ =>
        MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.centralAmountEqual
          1 (A / τ) (1 / τ) t) = (fun t : ℝ => 1 * (A / τ) * (1 / τ) * t *
        Real.exp (-(1 / τ) * t)) := rfl
    have hfun : alphaKernel A τ = (fun t : ℝ => 1 * (A / τ) * (1 / τ) * t *
        Real.exp (-(1 / τ) * t)) :=
      (funext fun t => alphaKernel_eq_centralAmountEqual A τ t hτ).trans hunfold
    have hfun2 : (fun t : ℝ => alphaKernel A τ t) = (fun t : ℝ => 1 * (A / τ) *
        (1 / τ) * t * Real.exp (-(1 / τ) * t)) :=
      (funext fun t => alphaKernel_eq_centralAmountEqual A τ t hτ).trans hunfold
    obtain ⟨hInt, hVal⟩ :=
      MathlibExt.Biology.Biophysics.Absorption.AUC.auc_equal_amount
        (F := 1) (D := A / τ) (ka := 1 / τ) hka
    have hAve : (1 : ℝ) * (A / τ) / (1 / τ) = A := by
      field_simp
    have hmono := alpha_strictMonoOn_Icc A τ hA hτ
    have hanti := alpha_strictAntiOn_Ici A τ hA hτ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun t => alphaKernel_eq_centralAmountEqual A τ t hτ
    · exact fun t _ => synInput_hasDerivAt A τ t hτne
    · exact fun t _ => alphaKernel_hasDerivAt A τ t hτne
    · exact hsyn0
    · exact hker0
    · intro u g hu hg hu0 hg0 t ht
      have hu_eq : ∀ s : ℝ, 0 ≤ s → u s = synInput A τ s := by
        have hx : ∀ s : ℝ, 0 ≤ s →
            HasDerivAt (u - synInput A τ) (-((u - synInput A τ) s) / τ) s := by
          intro s hs
          have h := (hu s hs).sub (synInput_hasDerivAt A τ s hτne)
          convert h using 1
          simp only [Pi.sub_apply]
          ring
        have hx0 : (u - synInput A τ) 0 = 0 := by simp [Pi.sub_apply, hu0, hsyn0]
        have hz := eq_zero_of_hasDerivAt_self hτne hx hx0
        intro s hs
        simpa [Pi.sub_apply, sub_eq_zero] using hz s hs
      have hg_eq : ∀ s : ℝ, 0 ≤ s → g s = alphaKernel A τ s := by
        have hx : ∀ s : ℝ, 0 ≤ s → HasDerivAt (g - alphaKernel A τ)
            (-((g - alphaKernel A τ) s) / τ) s := by
          intro s hs
          have h := (hg s hs).sub (alphaKernel_hasDerivAt A τ s hτne)
          convert h using 1
          rw [hu_eq s hs]
          simp only [Pi.sub_apply]
          ring
        have hx0 : (g - alphaKernel A τ) 0 = 0 := by simp [Pi.sub_apply, hg0, hker0]
        have hz := eq_zero_of_hasDerivAt_self hτne hx hx0
        intro s hs
        simpa [Pi.sub_apply, sub_eq_zero] using hz s hs
      exact hg_eq t ht
    · rwa [hfun]
    · rw [hfun2]
      exact hVal.trans hAve
    · have hexp1 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      have e : -τ / τ = (-1 : ℝ) := by
        field_simp
      unfold alphaKernel
      rw [e, Real.exp_neg]
      field_simp
    · intro t ht
      rcases le_total t τ with h | h
      · have htmem : t ∈ Set.Icc 0 τ := ⟨ht, h⟩
        have hpmem : τ ∈ Set.Icc 0 τ := ⟨hτ.le, le_rfl⟩
        exact (hmono.le_iff_le htmem hpmem).mpr h
      · rcases eq_or_lt_of_le h with h' | h'
        · rw [← h']
        · have htmem : t ∈ Set.Ici τ := le_of_lt h'
          have hpmem : τ ∈ Set.Ici τ := le_rfl
          exact le_of_lt (hanti hpmem htmem h')
    · intro t ht heq
      rcases lt_trichotomy t τ with h | h | h
      · have htmem : t ∈ Set.Icc 0 τ := ⟨ht, le_of_lt h⟩
        have hpmem : τ ∈ Set.Icc 0 τ := ⟨hτ.le, le_rfl⟩
        have hlt := hmono htmem hpmem h
        rw [heq] at hlt
        exact absurd hlt (lt_irrefl _)
      · exact h
      · have htmem : t ∈ Set.Ici τ := le_of_lt h
        have hpmem : τ ∈ Set.Ici τ := le_rfl
        have hlt := hanti hpmem htmem h
        rw [heq] at hlt
        exact absurd hlt (lt_irrefl _)
    · intro t _
      have hbase : HasDerivAt (fun s : ℝ => s⁻¹) (-1 / τ ^ 2) τ :=
        (hasDerivAt_id' τ).inv (by simpa using hτne)
      have hcm : HasDerivAt (fun s : ℝ => -t * s⁻¹) ((-t) * (-1 / τ ^ 2)) τ :=
        hbase.const_mul (-t)
      have hlin : HasDerivAt (fun s : ℝ => -t / s) (t / τ ^ 2) τ := by
        have heq : (fun s : ℝ => -t / s) = (fun s : ℝ => -t * s⁻¹) := by
          funext s
          rw [div_eq_mul_inv]
        rw [heq]
        convert hcm using 1
        field_simp
      have hφ : HasDerivAt (fun s : ℝ => Real.exp (-t / s))
          (Real.exp (-t / τ) * (t / τ ^ 2)) τ := hlin.exp
      have hlim := hφ.tendsto_slope
      have hmul := hlim.const_mul A
      have hset : ({s : ℝ | s ≠ τ}) = {τ}ᶜ := by
        ext s
        simp
      rw [hset]
      have hfunlim : (fun s => biexpKernel A s τ t) =
          (fun s => A * slope (fun u => Real.exp (-t / u)) τ s) := by
        funext s
        by_cases hs : s = τ
        · subst hs
          unfold biexpKernel
          simp
        · have h1 : s - τ ≠ 0 := sub_ne_zero.mpr hs
          have h2 : τ - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
          unfold biexpKernel
          rw [slope_def_module, smul_eq_mul]
          field_simp
          ring
      have hval : A * (Real.exp (-t / τ) * (t / τ ^ 2)) = alphaKernel A τ t := by
        unfold alphaKernel
        field_simp
      rw [hfunlim, ← hval]
      exact hmul

end WantedExt.Biology.SynapticKernel
