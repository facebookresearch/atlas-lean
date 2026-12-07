# Water Equivalent Depth

Water-equivalent depth in metres. A present layer `some (h, ρ)` has vertical thickness
`h` in metres and mean bulk density `ρ` in kg/m³, in that order; its depth is
`ρ * h / waterDensity`. An absent layer `none` has depth zero.
The physical interpretation assumes `0 < h` and `0 < ρ`; units are not checked by Lean.
