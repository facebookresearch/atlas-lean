/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Units.EngineeringQuantities

/-!
# Net capacity factor

## i. Overview

A plant's reference output for an interval is the energy it would deliver at its stated
power rating throughout that interval. We compare net electrical generation with this output.

## ii. Key definitions

- `Units.EngineeringQuantities.netCapacityFactor` uses one fixed rating, not a time series.

## iii. Table of contents

- A. Capacity factor on a net basis

## iv. References

- [U.S. Energy Information Administration, *Glossary* (Capacity factor)][eiaGlossaryC].
- [U.S. Energy Information Administration, *Monthly Energy Review*
  (November 2026, §8, Note 2, Nuclear Capacity)][eiaMerNov2026].
-/

@[expose] public section

namespace Units.EngineeringQuantities

/-! ## A. Capacity factor on a net basis -/

/-- For an interval of positive duration `T` and a specified constant electrical power rating
`P > 0`, the net capacity factor is `Gnet / (P * T)` as a fraction, not a percentage.
`Gnet` is net electrical energy over that interval, with no sign or upper bound imposed.
Use compatible units such as MWh, MW and h; the dimensions do not enforce the unit scales.
The positivity arguments restrict the physical domain even though Lean division is total.

Report the rating basis along with the net convention. This definition does not select a
statistical series or measure availability or thermal efficiency.

Source: [U.S. Energy Information Administration, *Glossary* (Capacity factor)][eiaGlossaryC]
for the ratio; [U.S. Energy Information Administration, *Monthly Energy Review*
(November 2026, §8, Note 2, Nuclear Capacity, monthly method through 2007)][eiaMerNov2026]
for a net example. The rating and duration here are arbitrary positive inputs. -/
noncomputable def netCapacityFactor (Gnet : WithDim (powerDim * Dimension.single .time) ℝ)
    (P : WithDim powerDim ℝ) (T : WithDim (Dimension.single ISQDimensionBase.time) ℝ)
    (_hP : 0 < P.val) (_hT : 0 < T.val) : ℝ :=
  Gnet.val / (P * T).val

end Units.EngineeringQuantities
