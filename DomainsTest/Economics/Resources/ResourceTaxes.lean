/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Resources.ResourceTaxes
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Tests for Hotelling arbitrage under resource taxes

* With `g(S) = -S`, `P(t) = e^t - e^{-t}/2`, `i = 1`, `π = 0` and no taxes (`θ*(0) = 1`, `θ̂* = 0`,
  `θ = 1`), the path `R(t) = S(t) = e^{-t}`, `λ(t) = e^t + e^{-t}/2` satisfies the stationarity
  system at every time, and the price grows at the Hotelling rate: `Ṗ / (P - g(S)) = i + π = 1`.
* With `g(S) = 2 - S`, `P(t) = e^t - e^{-t} + 4`, `i = 1`, `π = 0`, no cash flow tax and the sales
  tax factor `θ = 1/2`, the same extraction path with `λ(t) = (e^t + e^{-t})/2` satisfies the
  stationarity system, `Ṗ / (P - g(S)/θ) = 1`, and for `t > 0` the price grows more slowly than
  `(i + π)(P - g(S))`.
* With `g(S) = e^{-S}` and the price `0`, no extraction is optimal: every extraction plan has a
  nonpositive present value.
* With `g(S) = -S`, `i = 1`, `π = 0`, `P(u) = 2 + 3u/2` and the ad valorem tax `τ(u) = 1/2 + u/8`,
  at `t = 0` with the stock `-1/2`, the arbitrage condition and the wedge condition hold, and the
  tax grows at the neutral rate `(i + π) g(S) / P = 1/4`.
-/

namespace DomainsTest.Economics.Resources

open Set Filter Topology MeasureTheory
open Domains.Economics.Resources

/-! ### A path along which the price grows at the Hotelling rate -/

-- The model with `g(S) = -S`, `P(t) = e^t - e^{-t}/2`, `i = 1`, `π = 0` and no taxes.
noncomputable def modelA : ResourceTaxModel where
  S₀ := 1
  g S := -S
  P t := Real.exp t - Real.exp (-t) / 2
  i := 1
  π := 0
  θstar₀ := 1
  θhatStar := 0
  θ := 1
  differentiable_g := differentiable_neg
  deriv_g_neg x := by simp
  π_nonneg := le_rfl
  θstar₀_pos := one_pos
  θ_pos := one_pos
  θ_le_one := le_rfl
  θhatStar_lt := by norm_num

theorem deriv_gA (x : ℝ) : deriv modelA.g x = -1 := by
  change deriv (fun S : ℝ => -S) x = -1
  simp

theorem hasDerivAt_expNeg (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * -1) t :=
  (hasDerivAt_neg t).exp

theorem hasDerivAt_PA (t : ℝ) :
    HasDerivAt modelA.P (Real.exp t + Real.exp (-t) / 2) t := by
  have h : HasDerivAt (fun s : ℝ => Real.exp s - Real.exp (-s) / 2)
      (Real.exp t - Real.exp (-t) * -1 / 2) t :=
    (Real.hasDerivAt_exp t).sub ((hasDerivAt_expNeg t).div_const 2)
  exact h.congr_deriv (by ring)

-- The extraction path, the stock path and the shadow price.
noncomputable def RA (t : ℝ) : ℝ := Real.exp (-t)

noncomputable def SA (t : ℝ) : ℝ := Real.exp (-t)

noncomputable def lamA (t : ℝ) : ℝ := Real.exp t + Real.exp (-t) / 2

theorem isStationaryOn_A : modelA.IsStationaryOn RA SA lamA univ := by
  intro t _
  refine ⟨?_, ?_⟩
  · change Real.exp t + Real.exp (-t) / 2 =
      1 * (1 * (Real.exp t - Real.exp (-t) / 2) - -Real.exp (-t))
    ring
  · rw [deriv_gA]
    have h : HasDerivAt (fun s : ℝ => Real.exp s + Real.exp (-s) / 2)
        (Real.exp t + Real.exp (-t) * -1 / 2) t :=
      (Real.hasDerivAt_exp t).add ((hasDerivAt_expNeg t).div_const 2)
    refine h.congr_deriv ?_
    change Real.exp t + Real.exp (-t) * -1 / 2 =
      (1 + 0 - 0) * (Real.exp t + Real.exp (-t) / 2) + 1 * -1 * Real.exp (-t)
    ring

theorem hasDerivAt_SA (t : ℝ) : HasDerivAt SA (-RA t) t :=
  (hasDerivAt_expNeg t).congr_deriv (by simp [RA])

-- Along the path, `Ṗ / (P - g(S)) = i + π = 1` at every time.
example : ∀ t, modelA.i + modelA.π = deriv modelA.P t / (modelA.P t - modelA.g (SA t)) := by
  have hne : ∀ t ∈ (univ : Set ℝ), modelA.θ * modelA.P t - modelA.g (SA t) ≠ 0 := by
    intro t _
    change 1 * (Real.exp t - Real.exp (-t) / 2) - -Real.exp (-t) ≠ 0
    have := Real.exp_pos t
    have := Real.exp_pos (-t)
    nlinarith
  intro t
  exact (modelA.hotelling_arbitrage isOpen_univ isStationaryOn_A
    (fun t _ => (hasDerivAt_PA t).differentiableAt) (fun t _ => hasDerivAt_SA t) hne).2.2.2.1
    rfl rfl t (mem_univ t)

/-! ### A sales tax: the price grows more slowly than without taxes -/

-- The model with `g(S) = 2 - S`, `P(t) = e^t - e^{-t} + 4`, `i = 1`, `π = 0`, no cash flow tax and
-- the sales tax factor `θ = 1/2`.
noncomputable def modelD : ResourceTaxModel where
  S₀ := 1
  g S := 2 - S
  P t := Real.exp t - Real.exp (-t) + 4
  i := 1
  π := 0
  θstar₀ := 1
  θhatStar := 0
  θ := 1 / 2
  differentiable_g := by fun_prop
  deriv_g_neg x := by simp
  π_nonneg := le_rfl
  θstar₀_pos := one_pos
  θ_pos := by norm_num
  θ_le_one := by norm_num
  θhatStar_lt := by norm_num

theorem deriv_gD (x : ℝ) : deriv modelD.g x = -1 := by
  change deriv (fun S : ℝ => 2 - S) x = -1
  simp

theorem hasDerivAt_PD (t : ℝ) : HasDerivAt modelD.P (Real.exp t + Real.exp (-t)) t := by
  have h : HasDerivAt (fun s : ℝ => Real.exp s - Real.exp (-s) + 4)
      (Real.exp t - Real.exp (-t) * -1) t :=
    ((Real.hasDerivAt_exp t).sub (hasDerivAt_expNeg t)).add_const 4
  exact h.congr_deriv (by ring)

-- The shadow price `λ(t) = (e^t + e^{-t})/2`, along `R(t) = S(t) = e^{-t}`.
noncomputable def lamD (t : ℝ) : ℝ := (Real.exp t + Real.exp (-t)) / 2

theorem isStationaryOn_D : modelD.IsStationaryOn RA SA lamD univ := by
  intro t _
  refine ⟨?_, ?_⟩
  · change (Real.exp t + Real.exp (-t)) / 2 =
      1 * (1 / 2 * (Real.exp t - Real.exp (-t) + 4) - (2 - Real.exp (-t)))
    ring
  · rw [deriv_gD]
    have h : HasDerivAt (fun s : ℝ => (Real.exp s + Real.exp (-s)) / 2)
        ((Real.exp t + Real.exp (-t) * -1) / 2) t :=
      ((Real.hasDerivAt_exp t).add (hasDerivAt_expNeg t)).div_const 2
    refine h.congr_deriv ?_
    change (Real.exp t + Real.exp (-t) * -1) / 2 =
      (1 + 0 - 0) * ((Real.exp t + Real.exp (-t)) / 2) + 1 * -1 * Real.exp (-t)
    ring

-- For `t > 0`, `Ṗ / (P - g(S)/θ) = i + π - θ̂* = 1`, and `Ṗ < (i + π)(P - g(S))`.
example : ∀ t ∈ Ioi (0 : ℝ),
    modelD.i + modelD.π - modelD.θhatStar =
        deriv modelD.P t / (modelD.P t - modelD.g (SA t) / modelD.θ) ∧
      deriv modelD.P t < (modelD.i + modelD.π) * (modelD.P t - modelD.g (SA t)) := by
  have hne : ∀ t ∈ Ioi (0 : ℝ), modelD.θ * modelD.P t - modelD.g (SA t) ≠ 0 := by
    intro t _
    change 1 / 2 * (Real.exp t - Real.exp (-t) + 4) - (2 - Real.exp (-t)) ≠ 0
    have := Real.exp_pos t
    have := Real.exp_pos (-t)
    nlinarith
  have h := modelD.hotelling_arbitrage isOpen_Ioi (fun t _ => isStationaryOn_D t (mem_univ t))
    (fun t _ => (hasDerivAt_PD t).differentiableAt) (fun t _ => hasDerivAt_SA t) hne
  intro t ht
  have hg : 0 < modelD.g (SA t) := by
    change 0 < 2 - Real.exp (-t)
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp ht])
    linarith
  exact ⟨h.1 t ht, (h.2.2.2.2.2 rfl (by norm_num [modelD]) (by norm_num [modelD]) t ht hg).2⟩

/-! ### No extraction is optimal at a zero price -/

-- The model with `g(S) = e^{-S}` and the price `0`.
noncomputable def modelB : ResourceTaxModel where
  S₀ := 1
  g S := Real.exp (-S)
  P _ := 0
  i := 1
  π := 0
  θstar₀ := 1
  θhatStar := 0
  θ := 1
  differentiable_g := fun x => (Real.differentiable_exp.comp differentiable_neg) x
  deriv_g_neg x := by
    rw [(hasDerivAt_expNeg x).deriv]
    have := Real.exp_pos (-x)
    linarith
  π_nonneg := le_rfl
  θstar₀_pos := one_pos
  θ_pos := one_pos
  θ_le_one := le_rfl
  θhatStar_lt := by norm_num

example : modelB.IsOptimal (fun _ => 0) (fun _ => 1) := by
  have hzero : modelB.discountedCashFlow (fun _ => 0) (fun _ => 1) = fun _ => 0 := by
    funext u
    simp [ResourceTaxModel.discountedCashFlow]
  have hpv : modelB.presentValue (fun _ => 0) (fun _ => 1) = 0 := by
    simp [ResourceTaxModel.presentValue, hzero]
  refine ⟨⟨fun _ _ => le_rfl, rfl, fun t _ => ?_, ?_⟩, fun R S hRS => ?_⟩
  · simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ)
  · rw [hzero]
    exact integrableOn_zero
  · rw [hpv]
    refine setIntegral_nonpos measurableSet_Ioi fun u hu => ?_
    have hR := hRS.1 u (le_of_lt hu)
    have he1 := Real.exp_pos (-S u)
    have he2 := Real.exp_pos (-modelB.discountRate * u)
    change 1 * (1 * 0 * R u - Real.exp (-S u) * R u) * Real.exp (-modelB.discountRate * u) ≤ 0
    have := mul_nonneg (mul_nonneg he1.le hR) he2.le
    nlinarith

/-! ### The neutral growth rate of an ad valorem tax -/

-- The model with `g(S) = -S`, `i = 1`, `π = 0` and the price `P(u) = 2 + 3u/2`.
noncomputable def modelC : ResourceTaxModel where
  S₀ := -1 / 2
  g S := -S
  P u := 2 + 3 / 2 * u
  i := 1
  π := 0
  θstar₀ := 1
  θhatStar := 0
  θ := 1
  differentiable_g := differentiable_neg
  deriv_g_neg x := by simp
  π_nonneg := le_rfl
  θstar₀_pos := one_pos
  θ_pos := one_pos
  θ_le_one := le_rfl
  θhatStar_lt := by norm_num

-- The ad valorem tax rate `τ(u) = 1/2 + u/8`.
noncomputable def tauC (u : ℝ) : ℝ := 1 / 2 + u / 8

theorem hasDerivAt_PC (t : ℝ) : HasDerivAt modelC.P (3 / 2) t := by
  have h : HasDerivAt (fun u : ℝ => 2 + 3 / 2 * u) (3 / 2 * 1) t :=
    ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).const_add (2 : ℝ)
  rw [mul_one] at h
  exact h

theorem hasDerivAt_tauC (t : ℝ) : HasDerivAt tauC (1 / 8) t :=
  ((hasDerivAt_id t).div_const (8 : ℝ)).const_add (1 / 2 : ℝ)

-- At `t = 0`, the tax grows at the neutral rate `(i + π) g(S) / P = 1/4`.
example : deriv tauC 0 / tauC 0 = 1 / 4 := by
  have hP0 : modelC.P 0 = 2 := by norm_num [modelC]
  have hτ0 : tauC 0 = 1 / 2 := by norm_num [tauC]
  have hg : modelC.g (-1 / 2) = 1 / 2 := by
    change -(-1 / 2 : ℝ) = 1 / 2
    norm_num
  have hi : modelC.i + modelC.π = 1 := by norm_num [modelC]
  have hp : HasDerivAt (fun u => modelC.P u * (1 - tauC u))
      (3 / 2 * (1 - tauC 0) + modelC.P 0 * (0 - 1 / 8)) 0 :=
    (hasDerivAt_PC 0).mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_tauC 0))
  have h := modelC.neutral_ad_valorem_growth (τ := tauC) (Sₜ := -1 / 2) (t := 0)
    (by rw [hP0]; norm_num) (by rw [hτ0]; norm_num) (hasDerivAt_PC 0).differentiableAt
    (hasDerivAt_tauC 0).differentiableAt (by rw [hP0, hτ0, hg]; norm_num)
    (by rw [hp.deriv, hP0, hτ0, hg, hi]; norm_num)
  rw [h.2 (by rw [(hasDerivAt_tauC 0).deriv, (hasDerivAt_PC 0).deriv, hP0, hτ0, hi]; norm_num),
    hP0, hg, hi]
  norm_num

end DomainsTest.Economics.Resources
