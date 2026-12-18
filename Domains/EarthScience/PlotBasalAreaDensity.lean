/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.NNReal.Defs

/-!
# Basal area on a fixed plot

The inputs are the completed tally and the individual basal areas, not the field observations
used to obtain them. If the tally records land area in m², divide that area by `10000` to get
hectares before applying `EarthScience.plotBasalAreaDensity`. Stem areas stay in m².

## References

- [University of Minnesota Duluth, *Sampling Trees* (Density)][umdSamplingTrees]
-/

namespace EarthScience

open scoped NNReal

/-- For a fully surveyed fixed plot, `T` is the finite set of eligible stem IDs, `g i` is the
breast-height cross section of stem `i` in m², and `a` is the horizontal land area in hectares.
Both kinds of area are nonnegative reals. Only values of `g` on `T` enter the calculation.

The result records the total `B = ∑ i ∈ T, g i` in m², the surveyed area `a`, and an optional
basal-area density. For `0 < a` the density is `some (B / a)` in m²/ha, with expansion factor
`1 / a` per hectare. Thus an empty tally on positive area gives `(0, a, some 0)`. For `a = 0`
the result is `(B, 0, none)` rather than a density obtained by division by zero.

Source: [J. G. DuPlissis et al., *Woodland Stewardship*, 3rd ed.
(ch. 2, Basal Area, Fig. 2-6)][duplissis2019inventory] for summing cross sections per acre;
[University of Minnesota Duluth, *Sampling Trees*
(Density, 10 m by 10 m example; Basal Area)][umdSamplingTrees] for plot expansion and metric
units. The general hectare formula and the optional density convention are defined here. -/
@[expose] public noncomputable def plotBasalAreaDensity {StemId : Type*} (T : Finset StemId)
    (g : StemId → ℝ≥0) (a : ℝ≥0) : ℝ≥0 × ℝ≥0 × Option ℝ≥0 :=
  let B := ∑ i ∈ T, g i
  (B, a, if 0 < a then some (B / a) else none)

end EarthScience
