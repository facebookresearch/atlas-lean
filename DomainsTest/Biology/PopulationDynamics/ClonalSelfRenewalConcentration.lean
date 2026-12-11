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
