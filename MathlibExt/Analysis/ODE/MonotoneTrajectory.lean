/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import MathlibExt.Analysis.Calculus.IntervalInverseDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Changing the independent variable of a planar trajectory

The inverse and the reparametrised second component are differentiated on the actual image of the
first component, not on a larger presumed range. An integrable bound on the derivative on a full
ray gives a finite limit; for the inverse time this is the integral comparison for explosion.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace MathlibExt.Analysis.ODE

/-- Let `f` be continuous and strictly increasing on a real interval `S`. At `t ∈ S` suppose
`f` and `g` have derivatives `p ≠ 0` and `q` within `S`. On `f '' S`, the inverse of `f` and
`g` composed with that inverse have derivatives `1 / p` and `q / p` at `f t`, respectively.
No claim is made about the inverse outside `f '' S`.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, §3, equation (6); the interval formulation is derived here. -/
theorem hasDerivWithinAt_reparametrize {S : Set ℝ} [S.OrdConnected] {f g : ℝ → ℝ}
    {t p q : ℝ} (ht : t ∈ S) (hc : ContinuousOn f S) (hm : StrictMonoOn f S)
    (hf : HasDerivWithinAt f p S t) (hg : HasDerivWithinAt g q S t) (hp : p ≠ 0) :
    let T := Function.invFunOn f S
    HasDerivWithinAt T (1 / p) (f '' S) (f t) ∧
      HasDerivWithinAt (g ∘ T) (q / p) (f '' S) (f t) := by
  have : (f '' S).OrdConnected :=
    ((Set.OrdConnected.isPreconnected (s := S) inferInstance).image f hc).ordConnected
  have hbij := hm.injOn.bijOn_image
  have hmap := hbij.surjOn.mapsTo_invFunOn
  have hT := Real.hasDerivWithinAt_inverse_interval ht (Or.inl hm) hbij.mapsTo hmap
    hbij.invOn_invFunOn hf hp
  have hg' : HasDerivWithinAt g q S (Function.invFunOn f S (f t)) := by
    rwa [hm.injOn.leftInvOn_invFunOn ht]
  exact ⟨by simpa only [one_div] using hT, by
    simpa only [div_eq_mul_inv] using hg'.comp (f t) hT hmap⟩

/-- Let a real function `u` be continuous on `[c,∞)` and have derivative `d x` for `x > c`.
If `0 ≤ d x ≤ k x` for `x > c` and `k` is integrable on `[c,∞)`, then `u` has a finite limit at
infinity, between `u c` and `u c + ∫ x in (c,∞), k x`. In particular the inverse time along an
unbounded branch has a finite limit if its reciprocal velocity admits this integrable majorant.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, Appendix A, proof of Theorem 5(ii); the derivative comparison is derived here. -/
theorem exists_tendsto_of_deriv_le_integrable {u d k : ℝ → ℝ} {c : ℝ}
    (hc : ContinuousOn u (Ici c)) (hd : ∀ x, c < x → HasDerivAt u (d x) x)
    (hdk : ∀ x, c < x → 0 ≤ d x ∧ d x ≤ k x) (hk : IntegrableOn k (Ici c)) :
    ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ u c ≤ L ∧ L ≤ u c + ∫ x in Ioi c, k x := by
  have hm : MonotoneOn u (Ici c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici c) hc
    · rw [interior_Ici]
      exact fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(hd x hx).deriv]
      exact (hdk x hx).1
  have hb (x : ℝ) (hx : c ≤ x) : u x ≤ u c + ∫ z in Ioi c, k z := by
    have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hx
      (hc.mono Icc_subset_Ici_self) (fun y hy ↦ (hd y hy.1).hasDerivWithinAt)
      (hk.mono_set Icc_subset_Ici_self) (fun y hy ↦ (hdk y hy.1).2)
    rw [intervalIntegral.integral_of_le hx] at h
    have hbound : ∫ z in Ioc c x, k z ≤ ∫ z in Ioi c, k z :=
      setIntegral_mono_set (hk.mono_set Ioi_subset_Ici_self)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ (hdk y hy).1.trans (hdk y hy).2)
        (Filter.Eventually.of_forall fun _ hy ↦ hy.1)
    linarith
  let U (x : ℝ) := u (max c x)
  have hmU : Monotone U := fun _ _ h ↦ hm (le_max_left ..) (le_max_left ..) (max_le_max_left c h)
  have hupper (x : ℝ) : U x ≤ u c + ∫ z in Ioi c, k z := hb _ (le_max_left ..)
  have hlim := tendsto_atTop_ciSup hmU (show BddAbove (range U) from
    ⟨_, by rintro _ ⟨x, rfl⟩; exact hupper x⟩)
  have h := hlim.congr' (show U =ᶠ[atTop] u from (eventually_ge_atTop c).mono
    fun x hx ↦ by simp only [U, max_eq_right hx])
  exact ⟨_, h, ge_of_tendsto h ((eventually_ge_atTop c).mono fun x hx ↦ hm le_rfl hx hx),
    le_of_tendsto h ((eventually_ge_atTop c).mono fun x hx ↦ hb x hx)⟩

end MathlibExt.Analysis.ODE
