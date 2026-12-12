/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.ClonalSelfRenewalConcentration

/-! # Restricted versus ambient measure for the boundary example -/

open Set MeasureTheory

example : (volume.restrict (Ioo 0 1 \ SmithVolterraCantor.carrier))
    SmithVolterraCantor.carrier = 0 := by
  rw [Measure.restrict_apply SmithVolterraCantor.carrier_properties.1.measurableSet]
  have hd : Disjoint SmithVolterraCantor.carrier (Ioo 0 1 \ SmithVolterraCantor.carrier) :=
    disjoint_left.mpr fun _ hf h => h.2 hf
  rw [hd.inter_eq, measure_empty]

-- A density supported only on the removed set cannot itself have the positive equilibrium
-- mass, even before choosing a time trajectory or asking about convergence.
example : let F := SmithVolterraCantor.carrier
    let Ω := Ioo 0 1 \ F
    ¬ ∃ f : ℝ →₁[volume.restrict Ω] ℝ,
      (∀ᵐ x ∂volume.restrict Ω, x ∉ F → f x = 0) ∧ L1.integral f = 1 / 2 := by
  dsimp only
  rintro ⟨f, hf, hm⟩
  have hd : Disjoint (Ioo 0 1 \ SmithVolterraCantor.carrier) SmithVolterraCantor.carrier :=
    disjoint_left.mpr fun _ hx h => hx.2 h
  have hΩ : IsOpen (Ioo 0 1 \ SmithVolterraCantor.carrier) :=
    isOpen_Ioo.sdiff SmithVolterraCantor.carrier_properties.1
  have hz := (ClonalSelfRenewal.zero_mass_of_boundary_support hΩ.measurableSet hd
    (tendsto_const_nhds (x := f)) hf).1
  rw [hz, L1.integral_zero] at hm
  norm_num at hm

-- On a constant-fitness plateau the initial mature profile need not match the dividing
-- profile. Check both equations on the transient with an arbitrary zero-mass displacement.
example {Ω : Set ℝ} (hΩ : 0 < volume Ω) {w v₀ : ℝ →₁[volume.restrict Ω] ℝ}
    (hw : ∀ᵐ x ∂volume.restrict Ω, 0 < w x) (hv₀ : ∀ᵐ x ∂volume.restrict Ω, 0 < v₀ x)
    (hm : L1.integral w = 1 / 2) (hn : L1.integral v₀ = 1 / 2) :
    Filter.Tendsto (fun t : ℝ => w + Real.exp (-t) • (v₀ - w)) Filter.atTop (nhds w) := by
  let v t := w + Real.exp (-t) • (v₀ - w)
  have hmass (t : ℝ) : L1.integral (v t) = 1 / 2 := by
    simp [v, L1.integral_add, L1.integral_smul, L1.integral_sub, hm, hn]
  obtain ⟨_, _, hlim⟩ := ClonalSelfRenewal.concentration_of_compartment_equations
    (a := fun _ => (3 / 4 : ℝ)) (A := 3 / 4) (p := 1) (d := 1) (K := 1)
    measurable_const zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num)
    (Filter.Eventually.of_forall fun _ => ⟨by norm_num, le_rfl⟩) (by simpa using hΩ)
    (u := fun _ => w) (v := v) (du := fun _ => 0) (dv := fun t => -Real.exp (-t) • (v₀ - w))
    hw (by simpa [v] using hv₀) (fun t _ => hasDerivWithinAt_const _ _ _) (by
      intro t _
      have hd : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
        simpa only [Pi.neg_def, id_eq, mul_neg_one] using ((hasDerivAt_id t).neg).exp
      exact ((hd.smul_const (v₀ - w)).const_add w).hasDerivWithinAt) (by
      intro t _
      filter_upwards [Lp.coeFn_zero ℝ 1 (volume.restrict Ω)] with x hx
      rw [hx, hmass]; norm_num) (by
      intro t _
      filter_upwards [Lp.coeFn_smul (-Real.exp (-t)) (v₀ - w),
        Lp.coeFn_add w (Real.exp (-t) • (v₀ - w)),
        Lp.coeFn_smul (Real.exp (-t)) (v₀ - w)] with x h₁ h₂ h₃
      rw [hmass, h₁]
      simp only [v, h₂, Pi.add_apply, h₃, Pi.smul_apply, smul_eq_mul]
      ring)
  have hW : ((L1.integrable_coeFn w).indicator (measurableSet_eq_fun measurable_const
      measurable_const : MeasurableSet {x : ℝ | (3 / 4 : ℝ) = 3 / 4})).toL1 _ = w := by
    apply Lp.ext
    filter_upwards [(Integrable.coeFn_toL1 ((L1.integrable_coeFn w).indicator
      (measurableSet_eq_fun measurable_const measurable_const :
        MeasurableSet {x : ℝ | (3 / 4 : ℝ) = 3 / 4})))] with x hx
    exact hx.trans (Set.indicator_of_mem (s := {y : ℝ | (3 / 4 : ℝ) = 3 / 4}) rfl (⇑w))
  rw [hW, hm] at hlim
  norm_num at hlim
  exact hlim
