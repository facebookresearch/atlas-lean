/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MorphogenGradient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Separation.Basic

@[expose] public section

/-!
# Self-enhanced nonlinear morphogen degradation and amplitude robustness

For `D > 0`, `k > 0`, `n > 1` and source flux `j > 0`, the decaying power law
`c(x) = A (x + x₀) ^ (-p)`, with `p = 2 / (n - 1)`, an amplitude `A` fixed by `D`, `k`
and `n`, and a shift `x₀` fixed by `D`, `k`, `n` and the flux `j`, is an exact steady
state of `D c'' = k c ^ n` (for `x > 0`, with flux `j` at `0` and decay at infinity).
For a threshold `0 < θ < c(0)`, its French-flag threshold position
`x_θ = (A / θ) ^ (1 / p) - x₀` tends to the finite limit `(A / θ) ^ (1 / p)` as the
source flux tends to infinity, in contrast to the unbounded logarithmic drift of linear
gradients.

## Main results

* `powerExponent`, `powerAmplitude`, `powerShift`, `powerProfile`, `powerThresholdPosition`.
* `selfEnhancedDegradation_robustness`: positivity, the exact steady-state solution
  (positivity, strict decrease, smoothness, the nonlinear ODE, the flux condition and decay
  at infinity), the well-defined threshold, the bounded threshold shift with its limit, and
  the linear-model contrast (logarithmic shift and unbounded drift).

## References

* A. Eldar, D. Rosin, B.-Z. Shilo and N. Barkai, "Self-Enhanced Ligand Degradation
  Underlies Robustness of Morphogen Gradients", Developmental Cell 5(4) (2003), 635–646,
  Theoretical Analysis.
-/

open Real Set Filter Topology
open scoped ContDiff

namespace WantedExt.Biology.SelfEnhancedDegradation

/-- The power-law exponent `p = 2 / (n - 1)` for cooperativity `n > 1`. -/
noncomputable def powerExponent (n : ℝ) : ℝ :=
  2 / (n - 1)

/-- The power-law amplitude `A = (p (p + 1) D / k) ^ (1 / (n - 1))`. -/
noncomputable def powerAmplitude (D k n : ℝ) : ℝ :=
  (powerExponent n * (powerExponent n + 1) * D / k) ^ (1 / (n - 1))

/-- The shift `x₀(j) = (p D A / j) ^ (1 / (p + 1))` fixing the source flux `j`. -/
noncomputable def powerShift (D k n j : ℝ) : ℝ :=
  (powerExponent n * D * powerAmplitude D k n / j) ^ (1 / (powerExponent n + 1))

/-- The power-law steady-state profile `c(x) = A (x + x₀) ^ (-p)`. -/
noncomputable def powerProfile (D k n j x : ℝ) : ℝ :=
  powerAmplitude D k n * (x + powerShift D k n j) ^ (-powerExponent n)

/-- The nonlinear French-flag boundary `x_θ = (A / θ) ^ (1 / p) - x₀`. -/
noncomputable def powerThresholdPosition (D k n j θ : ℝ) : ℝ :=
  (powerAmplitude D k n / θ) ^ (1 / powerExponent n) - powerShift D k n j

private theorem exponent_pos (n : ℝ) (hn : 1 < n) : 0 < powerExponent n := by
  unfold powerExponent
  exact div_pos two_pos (sub_pos.2 hn)

private theorem exponent_add_one_pos (n : ℝ) (hn : 1 < n) :
    0 < powerExponent n + 1 := by
  have hp := exponent_pos n hn
  linarith

private theorem exponent_add_one_ne_zero (n : ℝ) (hn : 1 < n) :
    powerExponent n + 1 ≠ 0 :=
  (exponent_add_one_pos n hn).ne'

private theorem exponent_mul_sub_one (n : ℝ) (hn : 1 < n) :
    powerExponent n * (n - 1) = 2 := by
  unfold powerExponent
  field_simp

private theorem amplitude_base_pos (D k n : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hn : 1 < n) : 0 < powerExponent n * (powerExponent n + 1) * D / k := by
  have hp := exponent_pos n hn
  have hp1 := exponent_add_one_pos n hn
  exact div_pos (mul_pos (mul_pos hp hp1) hD) hk

private theorem amplitude_pos (D k n : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hn : 1 < n) : 0 < powerAmplitude D k n := by
  unfold powerAmplitude
  exact Real.rpow_pos_of_pos (amplitude_base_pos D k n hD hk hn) _

private theorem shift_base_pos (D k n j : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hn : 1 < n) (hj : 0 < j) :
    0 < powerExponent n * D * powerAmplitude D k n / j := by
  have hp := exponent_pos n hn
  have hA := amplitude_pos D k n hD hk hn
  exact div_pos (mul_pos (mul_pos hp hD) hA) hj

private theorem shift_pos (D k n j : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hn : 1 < n) (hj : 0 < j) : 0 < powerShift D k n j := by
  unfold powerShift
  exact Real.rpow_pos_of_pos (shift_base_pos D k n j hD hk hn hj) _

private theorem neg_exponent_mul (n : ℝ) (hn : 1 < n) :
    (-powerExponent n) * n = -(powerExponent n + 2) := by
  have h := exponent_mul_sub_one n hn
  have h2 : powerExponent n * n - powerExponent n = 2 := by
    calc powerExponent n * n - powerExponent n
        = powerExponent n * (n - 1) := by ring
      _ = 2 := h
  linarith

private theorem amplitude_rpow_sub_one (D k n : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hn : 1 < n) :
    (powerAmplitude D k n) ^ (n - 1)
      = powerExponent n * (powerExponent n + 1) * D / k := by
  unfold powerAmplitude
  have hbase : 0 ≤ powerExponent n * (powerExponent n + 1) * D / k :=
    (amplitude_base_pos D k n hD hk hn).le
  rw [one_div]
  exact Real.rpow_inv_rpow hbase (sub_pos.2 hn).ne'

private theorem shift_rpow_add_one (D k n j : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hn : 1 < n) (hj : 0 < j) :
    (powerShift D k n j) ^ (powerExponent n + 1)
      = powerExponent n * D * powerAmplitude D k n / j := by
  unfold powerShift
  have hbase : 0 ≤ powerExponent n * D * powerAmplitude D k n / j :=
    (shift_base_pos D k n j hD hk hn hj).le
  rw [one_div]
  exact Real.rpow_inv_rpow hbase (exponent_add_one_ne_zero n hn)

private theorem profile_pos (D k n j x : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hn : 1 < n) (hj : 0 < j) (hx : 0 ≤ x) :
    0 < powerProfile D k n j x := by
  unfold powerProfile
  have hA := amplitude_pos D k n hD hk hn
  have hs := shift_pos D k n j hD hk hn hj
  have hbase : 0 < x + powerShift D k n j := by linarith
  exact mul_pos hA (Real.rpow_pos_of_pos hbase _)

private theorem profile_strictAnti (D k n j : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hn : 1 < n) (hj : 0 < j) :
    StrictAntiOn (powerProfile D k n j) (Ici 0) := by
  have hA := amplitude_pos D k n hD hk hn
  have hs := shift_pos D k n j hD hk hn hj
  have hp := exponent_pos n hn
  have hneg : -powerExponent n < 0 := neg_lt_zero.2 hp
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := mem_Ici.1 hx
  have hxbase : 0 < x + powerShift D k n j := by linarith
  have hxy' : x + powerShift D k n j < y + powerShift D k n j := by
    linarith
  have hrpow : (y + powerShift D k n j) ^ (-powerExponent n)
      < (x + powerShift D k n j) ^ (-powerExponent n) :=
    Real.rpow_lt_rpow_of_neg hxbase hxy' hneg
  unfold powerProfile
  exact mul_lt_mul_of_pos_left hrpow hA

private theorem profile_contDiff (D k n j : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hn : 1 < n) (hj : 0 < j) :
    ContDiffOn ℝ ∞ (powerProfile D k n j) (Ici 0) := by
  have hs := shift_pos D k n j hD hk hn hj
  have h_inner : ContDiffOn ℝ ∞ (fun x : ℝ => x + powerShift D k n j) (Ici 0) := by
    simpa using (contDiffOn_id.add (contDiffOn_const (c := powerShift D k n j)))
  have hne : ∀ x ∈ Ici (0 : ℝ), x + powerShift D k n j ≠ 0 := by
    intro x hx
    have hx0 : 0 ≤ x := mem_Ici.1 hx
    exact ne_of_gt (by linarith : 0 < x + powerShift D k n j)
  have h_rpow : ContDiffOn ℝ ∞
      (fun x : ℝ => (x + powerShift D k n j) ^ (-powerExponent n)) (Ici 0) :=
    h_inner.rpow_const_of_ne hne
  have h_eq : powerProfile D k n j
      = (fun x : ℝ => powerAmplitude D k n * (x + powerShift D k n j) ^ (-powerExponent n)) :=
    rfl
  rw [h_eq]
  exact contDiffOn_const.mul h_rpow

private theorem profile_hasDerivAt (D k n j x : ℝ)
    (hx : x + powerShift D k n j ≠ 0) :
    HasDerivAt (powerProfile D k n j)
      (powerAmplitude D k n * (1 * (-powerExponent n)
        * (x + powerShift D k n j) ^ (-powerExponent n - 1))) x := by
  have h_inner : HasDerivAt (fun y : ℝ => y + powerShift D k n j) 1 x :=
    (hasDerivAt_id' x).add_const _
  have h_rpow : HasDerivAt (fun y : ℝ => (y + powerShift D k n j) ^ (-powerExponent n))
      (1 * (-powerExponent n) * (x + powerShift D k n j) ^ (-powerExponent n - 1)) x :=
    h_inner.rpow_const (Or.inl hx)
  have h_mul : HasDerivAt
      (fun y : ℝ => powerAmplitude D k n * (y + powerShift D k n j) ^ (-powerExponent n))
      (powerAmplitude D k n * (1 * (-powerExponent n)
        * (x + powerShift D k n j) ^ (-powerExponent n - 1))) x :=
    h_rpow.const_mul _
  have h_eq : (fun y : ℝ => powerAmplitude D k n * (y + powerShift D k n j) ^ (-powerExponent n))
      = powerProfile D k n j := rfl
  rw [h_eq] at h_mul
  exact h_mul

private theorem profile_deriv (D k n j x : ℝ)
    (hx : x + powerShift D k n j ≠ 0) :
    deriv (powerProfile D k n j) x
      = powerAmplitude D k n * (1 * (-powerExponent n)
        * (x + powerShift D k n j) ^ (-powerExponent n - 1)) :=
  (profile_hasDerivAt D k n j x hx).deriv

private theorem profile_second_deriv (D k n j x : ℝ)
    (hx : x + powerShift D k n j ≠ 0) :
    deriv (deriv (powerProfile D k n j)) x
      = powerAmplitude D k n * ((1 * (-powerExponent n))
        * (1 * (-powerExponent n - 1)
          * (x + powerShift D k n j) ^ (-powerExponent n - 1 - 1))) := by
  have h_inner : HasDerivAt (fun y : ℝ => y + powerShift D k n j) 1 x :=
    (hasDerivAt_id' x).add_const _
  have h_rpow : HasDerivAt
      (fun y : ℝ => (y + powerShift D k n j) ^ (-powerExponent n - 1))
      (1 * (-powerExponent n - 1)
        * (x + powerShift D k n j) ^ (-powerExponent n - 1 - 1)) x :=
    h_inner.rpow_const (Or.inl hx)
  have h_K : HasDerivAt
      (fun y : ℝ => (1 * (-powerExponent n))
        * (y + powerShift D k n j) ^ (-powerExponent n - 1))
      ((1 * (-powerExponent n)) * (1 * (-powerExponent n - 1)
        * (x + powerShift D k n j) ^ (-powerExponent n - 1 - 1))) x :=
    h_rpow.const_mul _
  have h_A : HasDerivAt
      (fun y : ℝ => powerAmplitude D k n * ((1 * (-powerExponent n))
        * (y + powerShift D k n j) ^ (-powerExponent n - 1)))
      (powerAmplitude D k n * ((1 * (-powerExponent n))
        * (1 * (-powerExponent n - 1)
          * (x + powerShift D k n j) ^ (-powerExponent n - 1 - 1)))) x :=
    h_K.const_mul _
  have hcont : ContinuousAt (fun y : ℝ => y + powerShift D k n j) x :=
    h_inner.continuousAt
  have hev : ∀ᶠ y in 𝓝 x, y + powerShift D k n j ≠ 0 :=
    hcont.tendsto.eventually_ne hx
  have heq : deriv (powerProfile D k n j) =ᶠ[𝓝 x]
      (fun y : ℝ => powerAmplitude D k n * ((1 * (-powerExponent n))
        * (y + powerShift D k n j) ^ (-powerExponent n - 1))) := by
    filter_upwards [hev] with y hy
    exact profile_deriv D k n j y hy
  have h_has : HasDerivAt (deriv (powerProfile D k n j))
      (powerAmplitude D k n * ((1 * (-powerExponent n))
        * (1 * (-powerExponent n - 1)
          * (x + powerShift D k n j) ^ (-powerExponent n - 1 - 1)))) x :=
    h_A.congr_of_eventuallyEq heq
  exact h_has.deriv

private theorem profile_ode (D k n j x : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hn : 1 < n) (hj : 0 < j) (hx : 0 < x) :
    D * deriv (deriv (powerProfile D k n j)) x
      = k * (powerProfile D k n j x) ^ n := by
  have hs := shift_pos D k n j hD hk hn hj
  have hA := amplitude_pos D k n hD hk hn
  have hp := exponent_pos n hn
  have hB : 0 < x + powerShift D k n j := by linarith
  have hBne : x + powerShift D k n j ≠ 0 := hB.ne'
  have hBle : 0 ≤ x + powerShift D k n j := hB.le
  have h2 := profile_second_deriv D k n j x hBne
  have hexp_eq : (-powerExponent n) * n = -powerExponent n - 1 - 1 := by
    have h := neg_exponent_mul n hn
    linarith
  have hA_pow : (powerAmplitude D k n) ^ n
      = powerAmplitude D k n * (powerExponent n * (powerExponent n + 1) * D / k) := by
    have hn_eq : n = 1 + (n - 1) := by ring
    have hbase := amplitude_rpow_sub_one D k n hD hk hn
    calc (powerAmplitude D k n) ^ n
        = (powerAmplitude D k n) ^ (1 + (n - 1)) := by rw [← hn_eq]
      _ = (powerAmplitude D k n) ^ (1 : ℝ) * (powerAmplitude D k n) ^ (n - 1) := by
          rw [Real.rpow_add hA]
      _ = powerAmplitude D k n * (powerExponent n * (powerExponent n + 1) * D / k) := by
          rw [Real.rpow_one, hbase]
  have h_rpow_base : 0 ≤ (x + powerShift D k n j) ^ (-powerExponent n) :=
    (Real.rpow_pos_of_pos hB _).le
  have h_prof_pow : (powerProfile D k n j x) ^ n
      = (powerAmplitude D k n) ^ n * (x + powerShift D k n j) ^ ((-powerExponent n) * n) := by
    unfold powerProfile
    rw [Real.mul_rpow hA.le h_rpow_base]
    congr 1
    rw [← Real.rpow_mul hBle]
  rw [h2, h_prof_pow, hexp_eq, hA_pow]
  have hkne : k ≠ 0 := hk.ne'
  field_simp
  ring

private theorem profile_flux (D k n j : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hn : 1 < n) (hj : 0 < j) :
    -D * deriv (powerProfile D k n j) 0 = j := by
  have hs := shift_pos D k n j hD hk hn hj
  have hA := amplitude_pos D k n hD hk hn
  have hp := exponent_pos n hn
  have hB : 0 < (0 : ℝ) + powerShift D k n j := by linarith
  have hBne : (0 : ℝ) + powerShift D k n j ≠ 0 := hB.ne'
  have h1 := profile_deriv D k n j 0 hBne
  have h0 : (0 : ℝ) + powerShift D k n j = powerShift D k n j := zero_add _
  have h_shift_pow := shift_rpow_add_one D k n j hD hk hn hj
  have hs_le : 0 ≤ powerShift D k n j := hs.le
  have hexp_neg : -powerExponent n - 1 = -(powerExponent n + 1) := by ring
  have h_rpow_neg : (powerShift D k n j) ^ (-powerExponent n - 1)
      = ((powerShift D k n j) ^ (powerExponent n + 1))⁻¹ := by
    rw [hexp_neg]
    exact Real.rpow_neg hs_le _
  rw [h1, h0, h_rpow_neg, h_shift_pow]
  have hpne : powerExponent n ≠ 0 := hp.ne'
  have hDne : D ≠ 0 := hD.ne'
  have hAne : powerAmplitude D k n ≠ 0 := hA.ne'
  have hjne : j ≠ 0 := hj.ne'
  field_simp

private theorem profile_tendsto (D k n j : ℝ) (_hD : 0 < D) (_hk : 0 < k)
    (hn : 1 < n) (_hj : 0 < j) :
    Tendsto (powerProfile D k n j) atTop (nhds 0) := by
  have hp := exponent_pos n hn
  have h_add : Tendsto (fun x : ℝ => x + powerShift D k n j) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have h_rpow : Tendsto (fun y : ℝ => y ^ (-powerExponent n)) atTop (nhds 0) := by
    have h : Tendsto (fun y : ℝ => y ^ (-powerExponent n)) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hp
    exact h
  have h_comp : Tendsto
      (fun x : ℝ => (x + powerShift D k n j) ^ (-powerExponent n)) atTop (nhds 0) :=
    h_rpow.comp h_add
  have h_mul : Tendsto
      (fun x : ℝ => powerAmplitude D k n * (x + powerShift D k n j) ^ (-powerExponent n))
      atTop (nhds (powerAmplitude D k n * 0)) :=
    h_comp.const_mul _
  have h_zero : powerAmplitude D k n * (0 : ℝ) = 0 := mul_zero _
  rw [h_zero] at h_mul
  have h_eq : powerProfile D k n j
      = (fun x : ℝ => powerAmplitude D k n * (x + powerShift D k n j) ^ (-powerExponent n)) :=
    rfl
  rw [h_eq]
  exact h_mul

private theorem shift_lt_of_lt (D k n j₁ j₂ : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hn : 1 < n) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) (hlt : j₁ < j₂) :
    powerShift D k n j₂ < powerShift D k n j₁ := by
  have hp := exponent_pos n hn
  have hp1 := exponent_add_one_pos n hn
  have hA := amplitude_pos D k n hD hk hn
  have hC : 0 < powerExponent n * D * powerAmplitude D k n :=
    mul_pos (mul_pos hp hD) hA
  have ha : 0 < 1 / (powerExponent n + 1) := one_div_pos.2 hp1
  have hdiv : powerExponent n * D * powerAmplitude D k n / j₂
      < powerExponent n * D * powerAmplitude D k n / j₁ := by
    have h1 : (1 : ℝ) / j₂ < 1 / j₁ := one_div_lt_one_div_of_lt hj₁ hlt
    have h2 : powerExponent n * D * powerAmplitude D k n * (1 / j₂)
        < powerExponent n * D * powerAmplitude D k n * (1 / j₁) :=
      mul_lt_mul_of_pos_left h1 hC
    have e1 : powerExponent n * D * powerAmplitude D k n / j₂
        = powerExponent n * D * powerAmplitude D k n * (1 / j₂) :=
      div_eq_mul_one_div _ _
    have e2 : powerExponent n * D * powerAmplitude D k n / j₁
        = powerExponent n * D * powerAmplitude D k n * (1 / j₁) :=
      div_eq_mul_one_div _ _
    rw [e1, e2]
    exact h2
  unfold powerShift
  exact Real.rpow_lt_rpow (div_nonneg hC.le hj₂.le) hdiv ha

private theorem threshold_pos_of_hθc (D k n j θ : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hn : 1 < n) (hj : 0 < j) (hθ : 0 < θ)
    (hθc : θ < powerProfile D k n j 0) :
    0 < powerThresholdPosition D k n j θ := by
  have hs := shift_pos D k n j hD hk hn hj
  have hA := amplitude_pos D k n hD hk hn
  have hp := exponent_pos n hn
  have hpne : powerExponent n ≠ 0 := hp.ne'
  have ha : 0 < 1 / powerExponent n := one_div_pos.2 hp
  have h_prof0 : powerProfile D k n j 0
      = powerAmplitude D k n * (powerShift D k n j) ^ (-powerExponent n) := by
    unfold powerProfile
    rw [zero_add]
  have h_rpow_inv : (powerShift D k n j) ^ (-powerExponent n)
      = ((powerShift D k n j) ^ powerExponent n)⁻¹ :=
    Real.rpow_neg hs.le _
  have h_shift_p : 0 < (powerShift D k n j) ^ powerExponent n :=
    Real.rpow_pos_of_pos hs _
  have hθlt : θ * (powerShift D k n j) ^ powerExponent n < powerAmplitude D k n := by
    have h1 : θ < powerAmplitude D k n / (powerShift D k n j) ^ powerExponent n := by
      rw [h_prof0, h_rpow_inv, ← div_eq_mul_inv] at hθc
      exact hθc
    have h2 := (lt_div_iff₀ h_shift_p).1 h1
    linarith
  have h_pow_lt : (powerShift D k n j) ^ powerExponent n
      < powerAmplitude D k n / θ := by
    have h2 : (powerShift D k n j) ^ powerExponent n * θ < powerAmplitude D k n := by
      linarith
    exact (lt_div_iff₀ hθ).2 h2
  have h_rpow_lt : ((powerShift D k n j) ^ powerExponent n) ^ (1 / powerExponent n)
      < (powerAmplitude D k n / θ) ^ (1 / powerExponent n) :=
    Real.rpow_lt_rpow h_shift_p.le h_pow_lt ha
  have h_shift_eq : ((powerShift D k n j) ^ powerExponent n) ^ (1 / powerExponent n)
      = powerShift D k n j := by
    rw [one_div]
    exact Real.rpow_rpow_inv hs.le hpne
  rw [h_shift_eq] at h_rpow_lt
  unfold powerThresholdPosition
  linarith

private theorem profile_threshold_eq (D k n j θ : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hn : 1 < n) (_hj : 0 < j) (hθ : 0 < θ) :
    powerProfile D k n j (powerThresholdPosition D k n j θ) = θ := by
  have hA := amplitude_pos D k n hD hk hn
  have hp := exponent_pos n hn
  have hpne : powerExponent n ≠ 0 := hp.ne'
  have hAθ : 0 ≤ powerAmplitude D k n / θ := (div_pos hA hθ).le
  have hexp : (1 / powerExponent n) * (-powerExponent n) = -1 := by
    field_simp
  have h_add : powerThresholdPosition D k n j θ + powerShift D k n j
      = (powerAmplitude D k n / θ) ^ (1 / powerExponent n) := by
    unfold powerThresholdPosition
    ring
  have h_Cpow : ((powerAmplitude D k n / θ) ^ (1 / powerExponent n)) ^ (-powerExponent n)
      = (powerAmplitude D k n / θ) ^ (-1 : ℝ) := by
    calc ((powerAmplitude D k n / θ) ^ (1 / powerExponent n)) ^ (-powerExponent n)
        = (powerAmplitude D k n / θ) ^ ((1 / powerExponent n) * (-powerExponent n)) := by
          rw [← Real.rpow_mul hAθ]
      _ = (powerAmplitude D k n / θ) ^ (-1 : ℝ) := by rw [hexp]
  have h_inv : (powerAmplitude D k n / θ) ^ (-1 : ℝ)
      = θ / powerAmplitude D k n := by
    rw [Real.rpow_neg_one]
    exact inv_div _ _
  unfold powerProfile
  rw [h_add, h_Cpow, h_inv]
  have hAne : powerAmplitude D k n ≠ 0 := hA.ne'
  field_simp

private theorem shift_tendsto_zero (D k n : ℝ) (_hD : 0 < D) (_hk : 0 < k)
    (hn : 1 < n) :
    Tendsto (fun j : ℝ => powerShift D k n j) atTop (nhds 0) := by
  have hp1 := exponent_add_one_pos n hn
  have ha : 0 < 1 / (powerExponent n + 1) := one_div_pos.2 hp1
  have h_div : Tendsto
      (fun j : ℝ => powerExponent n * D * powerAmplitude D k n / j) atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop tendsto_id _
  have h_rpow : Tendsto
      (fun j : ℝ => (powerExponent n * D * powerAmplitude D k n / j)
        ^ (1 / (powerExponent n + 1))) atTop (nhds 0) :=
    h_div.rpow_const_nhds_zero ha
  have h_eq : (fun j : ℝ => powerShift D k n j)
      = (fun j : ℝ => (powerExponent n * D * powerAmplitude D k n / j)
        ^ (1 / (powerExponent n + 1))) := rfl
  rw [h_eq]
  exact h_rpow

private theorem threshold_tendsto (D k n θ : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hn : 1 < n) :
    Tendsto (fun j : ℝ => powerThresholdPosition D k n j θ) atTop
      (nhds ((powerAmplitude D k n / θ) ^ (1 / powerExponent n))) := by
  have h_shift := shift_tendsto_zero D k n hD hk hn
  have h_sub : Tendsto
      (fun j : ℝ => (powerAmplitude D k n / θ) ^ (1 / powerExponent n)
        - powerShift D k n j) atTop
      (nhds ((powerAmplitude D k n / θ) ^ (1 / powerExponent n) - 0)) :=
    tendsto_const_nhds.sub h_shift
  have h_zero : (powerAmplitude D k n / θ) ^ (1 / powerExponent n) - (0 : ℝ)
      = (powerAmplitude D k n / θ) ^ (1 / powerExponent n) := sub_zero _
  rw [h_zero] at h_sub
  have h_eq : (fun j : ℝ => powerThresholdPosition D k n j θ)
      = (fun j : ℝ => (powerAmplitude D k n / θ) ^ (1 / powerExponent n)
        - powerShift D k n j) := rfl
  rw [h_eq]
  exact h_sub

private theorem linear_diff (D k j₁ j₂ θ : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) (hθ : 0 < θ) :
    MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition D k j₂ θ
        - MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition D k j₁ θ
      = MathlibExt.Biology.Dynamics.MorphogenGradient.decayLength D k * log (j₂ / j₁) := by
  have h := MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition_mul
    hj₁ hD hk hθ (div_pos hj₂ hj₁)
  rw [div_mul_cancel₀ _ hj₁.ne'] at h
  linarith

private theorem linear_tendsto (D k θ : ℝ) (hD : 0 < D) (hk : 0 < k)
    (hθ : 0 < θ) :
    Tendsto (fun j : ℝ =>
        MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition D k j θ)
      atTop atTop := by
  have hLam : 0 < MathlibExt.Biology.Dynamics.MorphogenGradient.decayLength D k :=
    MathlibExt.Biology.Dynamics.MorphogenGradient.decayLength_pos hD hk
  have h_mul : Tendsto (fun j : ℝ =>
      MathlibExt.Biology.Dynamics.MorphogenGradient.decayLength D k * log j)
      atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hLam
  have h_add : Tendsto (fun j : ℝ =>
      MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition D k 1 θ
        + MathlibExt.Biology.Dynamics.MorphogenGradient.decayLength D k * log j)
      atTop atTop :=
    Filter.tendsto_atTop_add_const_left _ _ h_mul
  have h_eq : (fun j : ℝ =>
        MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition D k 1 θ
          + MathlibExt.Biology.Dynamics.MorphogenGradient.decayLength D k * log j)
      =ᶠ[atTop] (fun j : ℝ =>
        MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition D k j θ) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with j hj
    have h := MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition_mul
      one_pos hD hk hθ hj
    rw [mul_one] at h
    exact h.symm
  exact Filter.Tendsto.congr' h_eq h_add

/-- For diffusivity `D > 0`, degradation coefficient `k > 0`, cooperativity `n > 1`, source fluxes
`0 < j₀ < j₀'` and a threshold `0 < θ < c(0)`, where `c` is the power-law profile at flux `j₀`,
self-enhanced nonlinear morphogen degradation yields an exact power-law steady state whose
French-flag threshold stays bounded under arbitrarily large source flux, in contrast to the
unbounded logarithmic drift of linear gradients. See A. Eldar, D. Rosin, B.-Z. Shilo and N. Barkai,
"Self-Enhanced Ligand Degradation Underlies Robustness of Morphogen Gradients", Developmental Cell
5(4) (2003), 635–646, Theoretical Analysis. -/
public theorem selfEnhancedDegradation_robustness (D k n j₀ j₀' θ : ℝ)
    (hD : 0 < D) (hk : 0 < k) (hn : 1 < n) (hj₀ : 0 < j₀) (hj : j₀ < j₀')
    (hθ : 0 < θ) (hθc : θ < powerProfile D k n j₀ 0) :
    0 < powerExponent n ∧
    0 < powerAmplitude D k n ∧
    (∀ j, 0 < j → 0 < powerShift D k n j) ∧
    (∀ j, 0 < j →
      (∀ x, 0 ≤ x → 0 < powerProfile D k n j x) ∧
      StrictAntiOn (powerProfile D k n j) (Ici 0) ∧
      ContDiffOn ℝ ∞ (powerProfile D k n j) (Ici 0) ∧
      (∀ x, 0 < x → D * deriv (deriv (powerProfile D k n j)) x
        = k * (powerProfile D k n j x) ^ n) ∧
      -D * deriv (powerProfile D k n j) 0 = j ∧
      Tendsto (powerProfile D k n j) atTop (nhds 0)) ∧
    0 < powerThresholdPosition D k n j₀ θ ∧
    powerProfile D k n j₀ (powerThresholdPosition D k n j₀ θ) = θ ∧
    0 < powerThresholdPosition D k n j₀' θ ∧
    powerProfile D k n j₀' (powerThresholdPosition D k n j₀' θ) = θ ∧
    0 < powerThresholdPosition D k n j₀' θ - powerThresholdPosition D k n j₀ θ ∧
    powerThresholdPosition D k n j₀' θ - powerThresholdPosition D k n j₀ θ
      = powerShift D k n j₀ - powerShift D k n j₀' ∧
    powerThresholdPosition D k n j₀' θ - powerThresholdPosition D k n j₀ θ
      < powerShift D k n j₀ ∧
    Tendsto (fun j => powerThresholdPosition D k n j θ) atTop
      (nhds ((powerAmplitude D k n / θ) ^ (1 / powerExponent n))) ∧
    MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition D k j₀' θ
        - MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition D k j₀ θ
      = MathlibExt.Biology.Dynamics.MorphogenGradient.decayLength D k * log (j₀' / j₀) ∧
    Tendsto (fun j =>
        MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition D k j θ)
      atTop atTop := by
  have hj₀' : 0 < j₀' := hj₀.trans hj
  have hp : 0 < powerExponent n := exponent_pos n hn
  have hA : 0 < powerAmplitude D k n := amplitude_pos D k n hD hk hn
  have h_shift : ∀ j, 0 < j → 0 < powerShift D k n j :=
    fun j hj => shift_pos D k n j hD hk hn hj
  have h_prof : ∀ j, 0 < j →
      (∀ x, 0 ≤ x → 0 < powerProfile D k n j x) ∧
      StrictAntiOn (powerProfile D k n j) (Ici 0) ∧
      ContDiffOn ℝ ∞ (powerProfile D k n j) (Ici 0) ∧
      (∀ x, 0 < x → D * deriv (deriv (powerProfile D k n j)) x
        = k * (powerProfile D k n j x) ^ n) ∧
      -D * deriv (powerProfile D k n j) 0 = j ∧
      Tendsto (powerProfile D k n j) atTop (nhds 0) := by
    intro j hj
    exact ⟨fun x hx => profile_pos D k n j x hD hk hn hj hx,
      profile_strictAnti D k n j hD hk hn hj,
      profile_contDiff D k n j hD hk hn hj,
      fun x hx => profile_ode D k n j x hD hk hn hj hx,
      profile_flux D k n j hD hk hn hj,
      profile_tendsto D k n j hD hk hn hj⟩
  have h_thresh : 0 < powerThresholdPosition D k n j₀ θ :=
    threshold_pos_of_hθc D k n j₀ θ hD hk hn hj₀ hθ hθc
  have h_eq : powerProfile D k n j₀ (powerThresholdPosition D k n j₀ θ) = θ :=
    profile_threshold_eq D k n j₀ θ hD hk hn hj₀ hθ
  have h_shift_lt : powerShift D k n j₀' < powerShift D k n j₀ :=
    shift_lt_of_lt D k n j₀ j₀' hD hk hn hj₀ hj₀' hj
  have h_thresh' : 0 < powerThresholdPosition D k n j₀' θ := by
    have h2 : 0 < (powerAmplitude D k n / θ) ^ (1 / powerExponent n)
        - powerShift D k n j₀ := h_thresh
    have h3 : (powerAmplitude D k n / θ) ^ (1 / powerExponent n)
        - powerShift D k n j₀' = powerThresholdPosition D k n j₀' θ := rfl
    rw [← h3]
    linarith
  have h_eq' : powerProfile D k n j₀' (powerThresholdPosition D k n j₀' θ) = θ :=
    profile_threshold_eq D k n j₀' θ hD hk hn hj₀' hθ
  have h_shift_eq : powerThresholdPosition D k n j₀' θ - powerThresholdPosition D k n j₀ θ
      = powerShift D k n j₀ - powerShift D k n j₀' := by
    unfold powerThresholdPosition
    ring
  have h_shift_pos : 0 < powerThresholdPosition D k n j₀' θ
      - powerThresholdPosition D k n j₀ θ := by
    rw [h_shift_eq]
    linarith
  have h_shift_lt_bound : powerThresholdPosition D k n j₀' θ
      - powerThresholdPosition D k n j₀ θ < powerShift D k n j₀ := by
    rw [h_shift_eq]
    have hs' := shift_pos D k n j₀' hD hk hn hj₀'
    linarith
  have h_thresh_lim : Tendsto (fun j => powerThresholdPosition D k n j θ) atTop
      (nhds ((powerAmplitude D k n / θ) ^ (1 / powerExponent n))) :=
    threshold_tendsto D k n θ hD hk hn
  have h_lin_diff : MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition D k j₀' θ
        - MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition D k j₀ θ
      = MathlibExt.Biology.Dynamics.MorphogenGradient.decayLength D k * log (j₀' / j₀) :=
    linear_diff D k j₀ j₀' θ hD hk hj₀ hj₀' hθ
  have h_lin_lim : Tendsto (fun j =>
        MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition D k j θ)
      atTop atTop :=
    linear_tendsto D k θ hD hk hθ
  exact ⟨hp, hA, h_shift, h_prof, h_thresh, h_eq, h_thresh', h_eq',
    h_shift_pos, h_shift_eq, h_shift_lt_bound, h_thresh_lim, h_lin_diff, h_lin_lim⟩

end WantedExt.Biology.SelfEnhancedDegradation
