/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace WantedExt.EarthScience

/-- Circular basal area of a stem, in square meters, from its recorded over-bark
diameter `d` in centimeters: `Real.pi * (d / 200) ^ 2`. The radius is `d / 2` centimeters, or
`d / 200` meters.

Source: University of Minnesota Duluth, Great Lakes Worm Watch, "Sampling Trees," "Basal Area"
(diameter scale, half-diameter radius, circle area and conversion to square meters),
https://wormwatch.d.umn.edu/research/research-methods/sampling-trees. -/
public noncomputable def stem_basal_area (d : ℝ) : ℝ :=
  Real.pi * (d / 200) ^ 2

/-- Circular basal area from a diameter tape: for a stem with recorded over-bark
diameter `d > 0` in centimeters at breast height, the circular basal area in square
meters is `stem_basal_area d = Real.pi * (d / 200) ^ 2`. The radius is `d / 2`
centimeters, hence `d / 200` meters, and the area is `π r ^ 2` for that radius. A
diameter-tape reading is already `d`; an ordinary tape gives circumference `C` and
needs `d = C / π` in the same units, giving `(C / 200) ^ 2 / π`. Dividing a
diameter-tape reading by `π` a second time is wrong by a factor of `π ^ 2`. On an
irregular stem this is the area of an equivalent circle, not an exact tracing.

Sources: University of Minnesota Duluth, Great Lakes Worm Watch, "Sampling Trees," for the
diameter scale, the half-diameter radius, the circle area and the metric conversion,
https://wormwatch.d.umn.edu/research/research-methods/sampling-trees; DuPlissis et al.,
_Woodland Stewardship_, 3rd ed., ch. 2, "Tree Diameter," for the ordinary-tape conversion
`d = C / π`, https://open.lib.umn.edu/woodlandstewardship/chapter/conducting-a-woodland-inventory/;
FAO, _National Forest Inventory Field Manual: Template_, §6.2.1 "Tree (Dbh) measurement," for
the over-bark measurement protocol, https://www.fao.org/4/ae578e/AE578E06.htm. The cited sources
do not prove the exact double-division identity or the disequality. -/
public theorem_wanted stem_basal_area_spec (d : ℝ) (hd : 0 < d) :
    let r_cm := d / 2
    let r_m := d / 200
    stem_basal_area d = Real.pi * (d / 200) ^ 2 ∧
    r_m = r_cm / 100 ∧
    stem_basal_area d = Real.pi * r_m ^ 2 ∧
    (∀ C : ℝ, 0 < C → stem_basal_area (C / Real.pi) = (C / 200) ^ 2 / Real.pi) ∧
    stem_basal_area (d / Real.pi) = stem_basal_area d / Real.pi ^ 2 ∧
    stem_basal_area (d / Real.pi) ≠ stem_basal_area d

end WantedExt.EarthScience
