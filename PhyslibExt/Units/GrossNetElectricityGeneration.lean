/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Units.EngineeringQuantities

/-!
# Gross and net electricity generation

Net electricity generation as gross generation less station-service consumption, in energy units.

## i. Overview

For a reporting boundary enclosing a generating station, a reporting interval and one energy unit,
let `G` be the gross electrical energy generated and `S` the electrical energy consumed for station
service or auxiliaries. Both carry the dimension power times time. Net generation is `G - S`; the
definition `grossNetElectricityGeneration` gives this quantity together with the proof that it
equals `G - S`.

## ii. Key results

- `WantedExt.Physics.grossNetElectricityGeneration`: net generation `G - S`.

## iii. Table of contents

- A. Net generation

## iv. References

- U.S. Energy Information Administration, *Glossary*, "Net generation" (gross generation less
  the electrical energy consumed at the generating station for station service or auxiliaries).
-/

@[expose] public section

namespace WantedExt.Physics

open Units.EngineeringQuantities

/-! ## A. Net generation -/

/-- Fix a reporting boundary enclosing a generating station, a reporting interval, and one
energy unit. Let `G` be the gross electrical energy generated and `S` the electrical energy
consumed for station service or auxiliaries in that context. Net electricity generation is
`Gnet = G - S`.

Both inputs represent electrical energy, not thermal energy input. Their dimension is power
times time, as in megawatt-hours, rather than power alone, as in megawatts. The shared boundary,
interval, energy unit, and electrical interpretation are semantic conventions for the inputs;
dimensional typing alone does not encode them. Real subtraction permits negative net generation.

Source: U.S. Energy Information Administration, *Glossary*, “Net generation”,
https://www.eia.gov/tools/glossary/index.php?id=N. -/
def grossNetElectricityGeneration
    (G S : WithDim (powerDim * Dimension.single .time) ℝ) :
    {Gnet : WithDim (powerDim * Dimension.single .time) ℝ // Gnet = G - S} :=
  ⟨G - S, rfl⟩

end WantedExt.Physics
