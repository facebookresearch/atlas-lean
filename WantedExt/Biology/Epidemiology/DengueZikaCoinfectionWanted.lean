/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.DengueZikaCoinfection

/-!
# The reproduction and invasion numbers of the dengue–Zika model are spectral radii

The next-generation construction of O. Olawoyin and C. Kribs for their dengue–Zika coinfection
model (`Domains.Biology.Epidemiology.DengueZikaCoinfection`): the basic reproduction number is
the spectral radius of `F V⁻¹` at the disease-free equilibrium and equals `max{ρ_d, R_z}`, and
the dengue invasion number is the spectral radius of the corresponding matrices at the
Zika-only equilibrium and factors as `R_d K_vd K_hd`. The local asymptotic stability of the
Zika-endemic equilibrium under `R_z > 1` and `R̃_d < 1` is, in the next-generation method, the
Hurwitz property of `F - V` there; `MathlibExt.Biology.Epidemiology.NextGenerationMatrix` has
the general equivalence with `R₀ < 1`.

## References

* O. Olawoyin and C. Kribs, "Coinfection, Altered Vector Infectivity, and Antibody-Dependent
  Enhancement: The Dengue-Zika Interplay", *Bulletin of Mathematical Biology* 82(1) (2020) 13,
  <https://doi.org/10.1007/s11538-019-00681-2>: the sections "Basic Reproductive Number" and
  "IRNs".
-/

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open Domains.Biology.Epidemiology.DengueZikaCoinfection

@[expose] public section

namespace WantedExt.Biology.Epidemiology.DengueZikaCoinfectionWanted

/-- **The basic reproduction number is the spectral radius at the disease-free equilibrium.**
For positive population sizes, rates and recovery-adjusted lifetimes, and nonnegative
transmission and modification factors, `ρ(F V⁻¹) = max{ρ_d, R_z}` for the matrices
`Model.dfeF` and `Model.dfeV`: the next-generation matrix is block diagonal by virus, the
dengue block contributes `ρ_d = √(R_d)` and the Zika block, which carries the sexual
transmission term on its diagonal, contributes `R_z`.

Source: O. Olawoyin and C. Kribs, "Coinfection, Altered Vector Infectivity, and
Antibody-Dependent Enhancement: The Dengue-Zika Interplay", *Bulletin of Mathematical Biology*
82(1) (2020) 13, https://doi.org/10.1007/s11538-019-00681-2, section "Basic Reproductive
Number". -/
theorem_wanted R0_dfe_eq_basicReproductionNumber (M : Model) (hNh : 0 < M.Nh) (hNv : 0 < M.Nv)
    (hμ : 0 < M.μ) (hμv : 0 < M.μv) (hγd : 0 ≤ M.γd) (hγz : 0 ≤ M.γz)
    (hβhd : 0 ≤ M.βhd) (hβhz : 0 ≤ M.βhz) (hβvd : 0 ≤ M.βvd) (hβvz : 0 ≤ M.βvz)
    (hβs : 0 ≤ M.βs) (hνd : 0 ≤ M.νd) (hνz : 0 ≤ M.νz) :
    R0 M.dfeF M.dfeV = M.basicReproductionNumber

/-- **The dengue invasion number is the spectral radius at the Zika-only equilibrium.** With
the dengue classes `I_d, I_c, J_d, I_dv, I_cv` as the infected ones and the resident Zika
infection treated as part of the environment, `ρ(F V⁻¹) = R_d K_vd K_hd` for the matrices
`irnDengueF` and `irnDengueV` at a Zika-only equilibrium.

Source: O. Olawoyin and C. Kribs, "Coinfection, Altered Vector Infectivity, and
Antibody-Dependent Enhancement: The Dengue-Zika Interplay", *Bulletin of Mathematical Biology*
82(1) (2020) 13, https://doi.org/10.1007/s11538-019-00681-2, section "Dengue IRN". -/
theorem_wanted R0_irnDengue_eq_dengueInvasionNumber {M : Model} {Sh Iz Rz Sv Izv : ℝ}
    (h : ZikaOnlyEquilibrium M Sh Iz Rz Sv Izv) (hNh : 0 < M.Nh) (hNv : 0 < M.Nv)
    (hμ : 0 < M.μ) (hμv : 0 < M.μv) (hγd : 0 ≤ M.γd) (hγz : 0 ≤ M.γz)
    (hβhd : 0 ≤ M.βhd) (hβhz : 0 ≤ M.βhz) (hβvd : 0 ≤ M.βvd) (hβvz : 0 ≤ M.βvz)
    (hβs : 0 ≤ M.βs) (hνd : 0 ≤ M.νd) (hkd : 0 ≤ M.kd) :
    R0 (irnDengueF M Sh Iz Rz Sv Izv) (irnDengueV M Iz Izv) =
      dengueInvasionNumber M Sh Iz Rz Sv Izv

/-- **The Zika-endemic equilibrium is stable when Zika spreads alone and dengue cannot invade
it.** Under `R_z > 1` and `R̃_d < 1`, the linearization of the dengue classes at the Zika-only
equilibrium, `F - V`, is Hurwitz, which is the next-generation criterion for the local
asymptotic stability of that equilibrium.

Source: O. Olawoyin and C. Kribs, "Coinfection, Altered Vector Infectivity, and
Antibody-Dependent Enhancement: The Dengue-Zika Interplay", *Bulletin of Mathematical Biology*
82(1) (2020) 13, https://doi.org/10.1007/s11538-019-00681-2, section "IRNs" ("the Zika-endemic
equilibrium is LAS when ZIKV can spread alone but dengue cannot invade it"). -/
theorem_wanted isHurwitz_irnDengue_of_dengueInvasionNumber_lt_one {M : Model}
    {Sh Iz Rz Sv Izv : ℝ} (h : ZikaOnlyEquilibrium M Sh Iz Rz Sv Izv) (hNh : 0 < M.Nh)
    (hNv : 0 < M.Nv) (hμ : 0 < M.μ) (hμv : 0 < M.μv) (hγd : 0 ≤ M.γd) (hγz : 0 ≤ M.γz)
    (hβhd : 0 ≤ M.βhd) (hβhz : 0 ≤ M.βhz) (hβvd : 0 ≤ M.βvd) (hβvz : 0 ≤ M.βvz)
    (hβs : 0 ≤ M.βs) (hνd : 0 ≤ M.νd) (hkd : 0 ≤ M.kd)
    (hz : 1 < M.zikaNumber) (hd : dengueInvasionNumber M Sh Iz Rz Sv Izv < 1) :
    (irnDengueF M Sh Iz Rz Sv Izv - irnDengueV M Iz Izv).IsHurwitz

end WantedExt.Biology.Epidemiology.DengueZikaCoinfectionWanted
