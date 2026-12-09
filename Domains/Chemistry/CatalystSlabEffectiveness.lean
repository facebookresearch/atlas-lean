/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Domains.Chemistry.Transport.CatalystSlab
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Internal effectiveness factor of a first-order catalyst slab

For positive diffusivity `D`, reaction constant `k`, half-thickness `L` and surface
concentration `cs`, a solution of the slab boundary-value problem has Thiele modulus
`Φ = L * sqrt (k / D) > 0` and mean normalized reaction rate
`η = (1 / L) * ∫ x in 0..L, k * c x / (k * cs) = tanh Φ / Φ`. The same factor equals the
surface-flux ratio `D * c' L / (k * L * cs)`, and the total reaction rate equals the surface
flux. The factor `g Φ = tanh Φ / Φ` satisfies `0 < g Φ < 1` for `Φ > 0`; `Φ * g Φ` tends to
one at infinity with `g` asymptotic to `1 / Φ`; `g` has right limit one at zero, extended
continuously by `g₀ 0 = 1`.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd edition, paperback, seventh printing (November 2026), Nob Hill Publishing, §7.4.2:
Equation 7.34 with `q = 0` and boundary conditions (pp. 370–371), Equations 7.36–7.37 (p. 371),
Table 7.3 and Equation 7.40 (p. 372); Thiele modulus, Equation 7.18.
https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/
-/

namespace Chemistry.Transport

open Filter Set
open scoped Topology

private lemma phi_pos {D k L : ℝ} (hD : 0 < D) (hk : 0 < k) (hL : 0 < L) :
    0 < L * Real.sqrt (k / D) :=
  mul_pos hL (Real.sqrt_pos.mpr (div_pos hk hD))

private lemma profile_eqOn {D k L cs : ℝ} {c c' : ℝ → ℝ}
    (hD : 0 < D) (hk : 0 < k) (hL : 0 < L)
    (hc : ∀ x ∈ Icc 0 L, HasDerivWithinAt c (c' x) (Icc 0 L) x)
    (hc' : ∀ x ∈ Icc 0 L, HasDerivWithinAt c' (k * c x / D) (Icc 0 L) x)
    (hmid : c' 0 = 0) (hsurf : c L = cs) :
    EqOn c (fun x ↦ cs * Real.cosh (L * Real.sqrt (k / D) * x / L) /
      Real.cosh (L * Real.sqrt (k / D))) (Icc 0 L) := by
  have hEq : EqOn c (fun x ↦ if k = 0 then cs else cs * Real.cosh (L * Real.sqrt (k / D) * x / L) /
      Real.cosh (L * Real.sqrt (k / D))) (Icc 0 L) :=
    (firstOrderReactionDiffusion_slab_iff hD hk.le hL cs c).mp ⟨c', hc, hc', hmid, hsurf⟩
  intro x hx
  simpa only [ite_eq_right hk.ne'] using hEq hx

private lemma integral_flux {D k L : ℝ} {c c' : ℝ → ℝ}
    (hD : 0 < D) (hL : 0 < L)
    (hc : ∀ x ∈ Icc 0 L, HasDerivWithinAt c (c' x) (Icc 0 L) x)
    (hc' : ∀ x ∈ Icc 0 L, HasDerivWithinAt c' (k * c x / D) (Icc 0 L) x)
    (hmid : c' 0 = 0) :
    (∫ x in 0..L, k * c x) = D * c' L := by
  have hcont : ContinuousOn c' (Icc 0 L) := fun x hx ↦ (hc' x hx).continuousWithinAt
  have hcontc : ContinuousOn c (Icc 0 L) := fun x hx ↦ (hc x hx).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo 0 L, HasDerivWithinAt c' (k * c x / D) (Ioi x) x := by
    intro x hx
    exact ((hc' x (Ioo_subset_Icc_self hx)).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)).hasDerivWithinAt
  have hci : ContinuousOn (fun x ↦ k * c x / D) (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    exact (hcontc.const_mul k).div_const D
  have hint : IntervalIntegrable (fun x ↦ k * c x / D) MeasureTheory.volume 0 L :=
    hci.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := c')
    (f' := fun x ↦ k * c x / D) hL.le hcont hderiv hint
  have hcongr : (∫ x in 0..L, k * c x) = ∫ x in 0..L, D * (k * c x / D) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hL.le]
    intro x hx
    field_simp [hD.ne']
  rw [hcongr, intervalIntegral.integral_const_mul, hftc, hmid, sub_zero]

private lemma eta_eq {D k L cs : ℝ} {c c' : ℝ → ℝ}
    (hD : 0 < D) (hk : 0 < k) (hL : 0 < L) (hcs : 0 < cs)
    (hc : ∀ x ∈ Icc 0 L, HasDerivWithinAt c (c' x) (Icc 0 L) x)
    (hc' : ∀ x ∈ Icc 0 L, HasDerivWithinAt c' (k * c x / D) (Icc 0 L) x)
    (hmid : c' 0 = 0) (hsurf : c L = cs) :
    (1 / L) * ∫ x in 0..L, k * c x / (k * cs) =
      Real.tanh (L * Real.sqrt (k / D)) / (L * Real.sqrt (k / D)) := by
  have hΦ : 0 < L * Real.sqrt (k / D) := phi_pos hD hk hL
  have hEq := profile_eqOn hD hk hL hc hc' hmid hsurf
  have hcosh : Real.cosh (L * Real.sqrt (k / D)) ≠ 0 := (Real.cosh_pos _).ne'
  have ha : (L * Real.sqrt (k / D)) / L ≠ 0 := div_ne_zero hΦ.ne' hL.ne'
  have hcongr : (∫ x in 0..L, k * c x / (k * cs)) =
      ∫ x in 0..L, Real.cosh (L * Real.sqrt (k / D) * x / L) /
        Real.cosh (L * Real.sqrt (k / D)) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hL.le]
    intro x hx
    simp only [hEq hx]
    field_simp [hk.ne', hcs.ne', hcosh]
  have hlinC : Continuous (fun y : ℝ ↦ L * Real.sqrt (k / D) * y / L) := by fun_prop
  have hsinhC : Continuous (fun y : ℝ ↦ Real.sinh (L * Real.sqrt (k / D) * y / L)) := by fun_prop
  have hcoshC : Continuous (fun y : ℝ ↦ Real.cosh (L * Real.sqrt (k / D) * y / L)) := by fun_prop
  have hfC : Continuous (fun y : ℝ ↦ Real.sinh (L * Real.sqrt (k / D) * y / L) /
      ((L * Real.sqrt (k / D)) / L)) := hsinhC.div_const _
  have hlinD : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ L * Real.sqrt (k / D) * y / L)
      ((L * Real.sqrt (k / D)) / L) x := by
    intro x
    have h := ((hasDerivAt_id' x).const_mul (L * Real.sqrt (k / D))).div_const L
    have hval : L * Real.sqrt (k / D) * 1 / L = (L * Real.sqrt (k / D)) / L := by ring
    rwa [hval] at h
  have hfD : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.sinh (L * Real.sqrt (k / D) * y / L) /
      ((L * Real.sqrt (k / D)) / L)) (Real.cosh (L * Real.sqrt (k / D) * x / L)) x := by
    intro x
    have h := (hlinD x).sinh.div_const ((L * Real.sqrt (k / D)) / L)
    rw [mul_div_cancel_right₀ _ ha] at h
    exact h
  have hfCont : ContinuousOn (fun y : ℝ ↦ Real.sinh (L * Real.sqrt (k / D) * y / L) /
      ((L * Real.sqrt (k / D)) / L)) (Icc 0 L) := hfC.continuousOn
  have hderiv : ∀ x ∈ Ioo 0 L, HasDerivWithinAt (fun y : ℝ ↦
      Real.sinh (L * Real.sqrt (k / D) * y / L) / ((L * Real.sqrt (k / D)) / L))
      (Real.cosh (L * Real.sqrt (k / D) * x / L)) (Ioi x) x :=
    fun x _ ↦ (hfD x).hasDerivWithinAt
  have hcoshI : ContinuousOn (fun y : ℝ ↦ Real.cosh (L * Real.sqrt (k / D) * y / L))
      (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    exact hcoshC.continuousOn
  have hint : IntervalIntegrable (fun y : ℝ ↦ Real.cosh (L * Real.sqrt (k / D) * y / L))
      MeasureTheory.volume 0 L := hcoshI.intervalIntegrable
  have hftc : (∫ x in 0..L, Real.cosh (L * Real.sqrt (k / D) * x / L)) =
      Real.sinh (L * Real.sqrt (k / D)) / ((L * Real.sqrt (k / D)) / L) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      (f := fun y : ℝ ↦ Real.sinh (L * Real.sqrt (k / D) * y / L) /
        ((L * Real.sqrt (k / D)) / L))
      (f' := fun y : ℝ ↦ Real.cosh (L * Real.sqrt (k / D) * y / L)) hL.le hfCont hderiv hint
    simpa [mul_div_cancel_right₀ (L * Real.sqrt (k / D)) hL.ne', Real.sinh_zero] using h
  have hdiv : (∫ x in 0..L, Real.cosh (L * Real.sqrt (k / D) * x / L) /
      Real.cosh (L * Real.sqrt (k / D))) =
      (∫ x in 0..L, Real.cosh (L * Real.sqrt (k / D) * x / L)) /
        Real.cosh (L * Real.sqrt (k / D)) :=
    intervalIntegral.integral_div _ _
  rw [hcongr, hdiv, hftc, Real.tanh_eq_sinh_div_cosh]
  field_simp [hL.ne', hΦ.ne', hcosh, ha]

private lemma eta_flux {D k L cs : ℝ} {c c' : ℝ → ℝ}
    (hD : 0 < D) (hk : 0 < k) (hL : 0 < L) (hcs : 0 < cs)
    (hc : ∀ x ∈ Icc 0 L, HasDerivWithinAt c (c' x) (Icc 0 L) x)
    (hc' : ∀ x ∈ Icc 0 L, HasDerivWithinAt c' (k * c x / D) (Icc 0 L) x)
    (hmid : c' 0 = 0) :
    (1 / L) * ∫ x in 0..L, k * c x / (k * cs) = D * c' L / (k * L * cs) := by
  have hflux := integral_flux hD hL hc hc' hmid
  have hdiv : (∫ x in 0..L, k * c x / (k * cs)) = (∫ x in 0..L, k * c x) / (k * cs) :=
    intervalIntegral.integral_div _ _
  have hkcs : k * cs ≠ 0 := mul_ne_zero hk.ne' hcs.ne'
  have hklcs : k * L * cs ≠ 0 := mul_ne_zero (mul_ne_zero hk.ne' hL.ne') hcs.ne'
  rw [hdiv, hflux]
  field_simp [hL.ne', hk.ne', hcs.ne', hkcs, hklcs]

private lemma g_bounds (φ : ℝ) (hφ : 0 < φ) :
    0 < Real.tanh φ / φ ∧ Real.tanh φ / φ < 1 := by
  have htanh : 0 < Real.tanh φ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hφ) (Real.cosh_pos _)
  refine ⟨div_pos htanh hφ, ?_⟩
  rw [div_lt_one hφ, Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos φ)]
  have hcont : ContinuousOn (fun x : ℝ ↦ x * Real.cosh x - Real.sinh x) (Icc 0 φ) :=
    (by fun_prop : Continuous (fun x : ℝ ↦ x * Real.cosh x - Real.sinh x)).continuousOn
  have hder : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ x * Real.cosh x - Real.sinh x)
      (x * Real.sinh x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.cosh y) (1 * Real.cosh x + x * Real.sinh x) x :=
      (hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)
    have h2 : HasDerivAt (fun y : ℝ ↦ y * Real.cosh y - Real.sinh y)
        ((1 * Real.cosh x + x * Real.sinh x) - Real.cosh x) x :=
      h1.sub (Real.hasDerivAt_sinh x)
    rw [show (1 * Real.cosh x + x * Real.sinh x) - Real.cosh x = x * Real.sinh x by ring] at h2
    exact h2
  obtain ⟨c, hcIoo, hceq⟩ := exists_hasDerivAt_eq_slope
    (fun x : ℝ ↦ x * Real.cosh x - Real.sinh x) (fun x : ℝ ↦ x * Real.sinh x)
    hφ hcont (fun x _ ↦ hder x)
  have hcpos : 0 < c * Real.sinh c := mul_pos hcIoo.1 (Real.sinh_pos_iff.mpr hcIoo.1)
  have hh0 : (0:ℝ) * Real.cosh 0 - Real.sinh 0 = 0 := by simp [Real.sinh_zero]
  simp only [hh0, sub_zero] at hceq
  rw [hceq] at hcpos
  have hmul := mul_pos hcpos hφ
  rw [div_mul_cancel₀ _ hφ.ne'] at hmul
  exact sub_pos.mp hmul

private lemma tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h21 : Tendsto (fun x : ℝ ↦ 2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop two_pos
  have he : Tendsto (fun x : ℝ ↦ Real.exp (2 * x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp h21
  have he1 : Tendsto (fun x : ℝ ↦ Real.exp (2 * x) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 he
  have h0 : Tendsto (fun x : ℝ ↦ 2 / (Real.exp (2 * x) + 1)) atTop (𝓝 0) :=
    he1.const_div_atTop 2
  have h1 : Tendsto (fun x : ℝ ↦ 1 - 2 / (Real.exp (2 * x) + 1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub h0
    simpa using h
  have heq : (fun x : ℝ ↦ 1 - 2 / (Real.exp (2 * x) + 1)) =ᶠ[atTop] Real.tanh := by
    apply Eventually.of_forall
    intro x
    simp only [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    rw [show (2:ℝ) * x = x + x by ring, Real.exp_add]
    have hE : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have hsum : Real.exp x + (Real.exp x)⁻¹ ≠ 0 :=
      ne_of_gt (add_pos (Real.exp_pos x) (inv_pos.mpr (Real.exp_pos x)))
    have hexp1 : Real.exp x * Real.exp x + 1 ≠ 0 :=
      ne_of_gt (add_pos (mul_pos (Real.exp_pos x) (Real.exp_pos x)) zero_lt_one)
    field_simp [hE, hsum, hexp1]
    ring
  exact Tendsto.congr' heq h1

private lemma phi_mul_g : Tendsto (fun φ : ℝ ↦ φ * (Real.tanh φ / φ)) atTop (𝓝 1) := by
  have heq : Real.tanh =ᶠ[atTop] (fun φ : ℝ ↦ φ * (Real.tanh φ / φ)) := by
    filter_upwards [eventually_ne_atTop (0:ℝ)] with φ hφ
    have hcalc : φ * (Real.tanh φ / φ) = Real.tanh φ := by
      rw [mul_comm, div_mul_cancel₀ _ hφ]
    exact hcalc.symm
  exact Tendsto.congr' heq tanh_atTop

private lemma g_isEquiv :
    Asymptotics.IsEquivalent atTop (fun φ : ℝ ↦ Real.tanh φ / φ) (fun φ : ℝ ↦ 1 / φ) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have heq : Real.tanh =ᶠ[atTop]
      ((fun φ : ℝ ↦ Real.tanh φ / φ) / (fun φ : ℝ ↦ 1 / φ)) := by
    filter_upwards [eventually_ne_atTop (0:ℝ)] with φ hφ
    have hφ' : (1:ℝ) / φ ≠ 0 := one_div_ne_zero hφ
    simp only [Pi.div_apply]
    rw [eq_div_iff hφ', mul_one_div]
  exact Tendsto.congr' heq tanh_atTop

private lemma hasDeriv_tanh_one : HasDerivAt Real.tanh 1 0 := by
  have h := (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (ne_of_gt (Real.cosh_pos 0))
  rw [Real.sinh_zero, Real.cosh_zero] at h
  simp only [mul_one, mul_zero, sub_zero, one_pow, div_one] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
    (Real.tanh_eq_sinh_div_cosh x).trans (Pi.div_apply _ _ _).symm)

private lemma g_nhdsNE : Tendsto (fun φ : ℝ ↦ Real.tanh φ / φ) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
  have h := hasDeriv_tanh_one.tendsto_slope
  have heq : (slope Real.tanh 0) =ᶠ[𝓝[≠] (0:ℝ)] (fun φ : ℝ ↦ Real.tanh φ / φ) := by
    filter_upwards [self_mem_nhdsWithin] with φ hφ
    simp only [slope, Real.tanh_zero, sub_zero]
    rw [vsub_eq_sub, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
  exact Tendsto.congr' heq h

private lemma g_nhdsWithin : Tendsto (fun φ : ℝ ↦ Real.tanh φ / φ) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hsub : Ioi (0:ℝ) ⊆ {0}ᶜ :=
    fun x hx ↦ mem_compl_singleton_iff.mpr (ne_of_gt (mem_Ioi.mp hx))
  exact g_nhdsNE.mono_left (nhdsWithin_mono 0 hsub)

private lemma cont_g0 :
    Continuous (fun φ : ℝ ↦ if φ = 0 then (1:ℝ) else Real.tanh φ / φ) := by
  have heq : (fun φ : ℝ ↦ if φ = 0 then (1:ℝ) else Real.tanh φ / φ) =
      Function.update (fun φ : ℝ ↦ Real.tanh φ / φ) 0 1 := by
    funext φ
    by_cases h : φ = 0 <;> simp [h]
  rw [heq, continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [continuousAt_update_same]
    exact g_nhdsNE
  · rw [continuousAt_update_of_ne hx]
    have hdivC : Continuous ((fun φ : ℝ ↦ Real.sinh φ) / (fun φ : ℝ ↦ Real.cosh φ)) :=
      Real.continuous_sinh.div Real.continuous_cosh (fun y ↦ (Real.cosh_pos y).ne')
    have h : ContinuousAt ((fun φ : ℝ ↦ Real.sinh φ) / (fun φ : ℝ ↦ Real.cosh φ)) x :=
      hdivC.continuousAt
    have htanh : ContinuousAt (fun φ : ℝ ↦ Real.tanh φ) x :=
      h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
        (Real.tanh_eq_sinh_div_cosh y).trans (Pi.div_apply _ _ _).symm)
    exact htanh.div continuousAt_id hx

/-- **Internal effectiveness factor of a first-order catalyst slab.** For positive diffusivity
`D`, reaction constant `k`, half-thickness `L`, and surface concentration `cs`, a solution of the
boundary-value problem in `firstOrderReactionDiffusion_slab_iff` has Thiele modulus
`Φ = L * sqrt (k / D) > 0`. Its mean reaction rate, normalized at `cs`, is
`η = (1 / L) * ∫ x in 0..L, k * c x / (k * cs) = tanh Φ / Φ`. The same factor is
`D * c' L / (k * L * cs)`, with total reaction rate equal to surface flux. The named derivative
`c'` and the steady balance use derivatives within the closed interval, including its endpoints.

For every positive modulus, `0 < g Φ < 1`, where `g Φ = tanh Φ / Φ`. At infinity,
`Φ * g Φ` tends to one and `g Φ` is asymptotic to `1 / Φ`. At zero, `g` has right limit one;
setting its value there to one gives a continuous extension. This rate-limited limit does not
evaluate the defining reaction-rate ratio at `k = 0`, where it is `0 / 0`.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd edition, paperback, seventh printing (November 2026), Nob Hill Publishing, §7.4.2:
Equation 7.34 with `q = 0` and boundary conditions (pp. 370–371), Equations 7.36–7.37 (p. 371),
Table 7.3 and Equation 7.40 (p. 372); Thiele modulus, Equation 7.18.
https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/ -/
public theorem effectivenessFactor_slab {D k L cs : ℝ} {c c' : ℝ → ℝ}
    (hD : 0 < D) (hk : 0 < k) (hL : 0 < L) (hcs : 0 < cs)
    (hc : ∀ x ∈ Icc 0 L, HasDerivWithinAt c (c' x) (Icc 0 L) x)
    (hc' : ∀ x ∈ Icc 0 L, HasDerivWithinAt c' (k * c x / D) (Icc 0 L) x)
    (hmid : c' 0 = 0) (hsurf : c L = cs) :
    let Φ := L * Real.sqrt (k / D)
    let η := (1 / L) * ∫ x in 0..L, k * c x / (k * cs)
    let g := fun φ : ℝ ↦ Real.tanh φ / φ
    let g₀ := fun φ : ℝ ↦ if φ = 0 then 1 else g φ
    0 < Φ ∧
      η = g Φ ∧
      η = D * c' L / (k * L * cs) ∧
      (∫ x in 0..L, k * c x) = D * c' L ∧
      (∀ φ : ℝ, 0 < φ → 0 < g φ ∧ g φ < 1) ∧
      Tendsto (fun φ ↦ φ * g φ) atTop (𝓝 1) ∧
      Asymptotics.IsEquivalent atTop g (fun φ ↦ 1 / φ) ∧
      Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Continuous g₀ ∧ g₀ 0 = 1
    := by
  refine ⟨phi_pos hD hk hL, eta_eq hD hk hL hcs hc hc' hmid hsurf,
    eta_flux hD hk hL hcs hc hc' hmid, integral_flux hD hL hc hc' hmid, g_bounds,
    phi_mul_g, g_isEquiv, g_nhdsWithin, cont_g0, ite_eq_left rfl⟩

end Chemistry.Transport
