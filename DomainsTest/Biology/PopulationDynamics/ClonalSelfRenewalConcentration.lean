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
