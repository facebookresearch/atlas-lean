/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Units.EngineeringQuantities

namespace WantedExt.Physics

open Units.EngineeringQuantities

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
public def_wanted grossNetElectricityGeneration
    (G S : WithDim (powerDim * Dimension.single .time) ℝ) :
    {Gnet : WithDim (powerDim * Dimension.single .time) ℝ // Gnet = G - S}

end WantedExt.Physics
