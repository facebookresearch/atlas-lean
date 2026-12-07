/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

namespace WantedExt.EarthScience

/-- For a fixed root zone from the soil surface to depth `Zr > 0` metres, with horizontal
area `A > 0` square metres, let `Vbulk = A * Zr` be its bulk soil volume and `Vwater` its
water volume, both in cubic metres. The volumetric water content `θ = Vwater / Vbulk`
is homogeneous or a representative volume average over this same zone, with
`0 ≤ θ ≤ θsat` and fixed saturated content `0 ≤ θsat ≤ 1`.

Its total water storage `S`, the equivalent water depth in millimetres over the same
area, satisfies `S = 1000 * (Vwater / A) = 1000 * Zr * θ`: the area cancels and the
factor `1000` converts metres to millimetres. The root-zone boundaries are fixed.

Sources: C. Brouwer, A. Goffeau and M. Heibloem, *Introduction to Irrigation*, FAO
Irrigation Water Management Training Manual No. 1 (1985), Chapter 2, §§2.3.1–2.3.4
and 2.4, https://www.fao.org/4/R4082E/r4082e03.htm, for the volume-to-area conversion
and volumetric content; R. G. Allen, L. S. Pereira, D. Raes and M. Smith,
*Crop Evapotranspiration*, FAO Irrigation and Drainage Paper 56 (1998), Chapter 8,
equations (82) and (87), https://www.fao.org/4/x0490e/x0490e0e.htm, for the root-zone
depth/content and depletion conventions. Here `S` is total storage. -/
public theorem_wanted root_zone_water_storage {A Zr θsat θ Vbulk Vwater S : ℝ}
    (hA : 0 < A) (hZr : 0 < Zr)
    (hθsat_nonneg : 0 ≤ θsat) (hθsat_le_one : θsat ≤ 1)
    (hθ_nonneg : 0 ≤ θ) (hθ_le_sat : θ ≤ θsat)
    (hbulk : Vbulk = A * Zr) (hcontent : θ = Vwater / Vbulk)
    (hstorage : S = 1000 * (Vwater / A)) :
    S = 1000 * Zr * θ

end WantedExt.EarthScience
