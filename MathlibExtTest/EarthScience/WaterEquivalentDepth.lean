/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.EarthScience.WaterEquivalentDepth

import Mathlib.Tactic.NormNum

/-!
# Tests for water-equivalent depth

These examples exercise `WantedExt.EarthScience.water_equivalent_depth` for an absent
layer and a layer of thickness `2` m and density `500` kg/m³. They use both directions
of the equal-mass characterisation, obtain converted depth `1` m, and reject `2` m.

## Main results

The examples check absence, conversion, conservation of mass per horizontal area,
and uniqueness through `WantedExt.EarthScience.water_equivalent_depth`.

Source: J. G. Cogley et al., *Glossary of Glacier Mass Balance and Related Terms*
(IACS/UNESCO, 2011), §4.1, “Mass balance of a column,” figure 1, and “Water equivalent,”
printed p. 96.
https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=106
-/

public section

namespace MathlibExtTest.EarthScience.WaterEquivalentDepth

open WantedExt.EarthScience

example : waterEquivalentDepth none = 0 :=
  water_equivalent_depth.1

example : waterEquivalentDepth (some (2, 500)) = 1 := by
  exact ((water_equivalent_depth.2 2 500 (by norm_num) (by norm_num) 1).mp
    (by norm_num [waterDensity])).symm

example : waterDensity * waterEquivalentDepth (some (2, 500)) = (500 : ℝ) * 2 := by
  exact (water_equivalent_depth.2 2 500 (by norm_num) (by norm_num)
    (waterEquivalentDepth (some (2, 500)))).mpr rfl

example : waterEquivalentDepth (some (2, 500)) ≠ 2 := by
  intro hd
  have hm := (water_equivalent_depth.2 2 500 (by norm_num) (by norm_num) 2).mpr hd.symm
  norm_num [waterDensity] at hm

end MathlibExtTest.EarthScience.WaterEquivalentDepth
