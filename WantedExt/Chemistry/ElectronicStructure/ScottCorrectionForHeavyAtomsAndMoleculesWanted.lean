/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Domains.Chemistry.ElectronicStructure.ElectronicStructureModels

/-! # Scott correction theorem for heavy atoms and molecules -/

@[expose] public section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

open Filter

/-- The Scott correction. Hartree atomic units (kinetic energy `-½ Δ`), `q ≥ 1` spin states.
Fix `K ≥ 1` nuclei with relative charges `zₖ > 0`, `∑ₖ zₖ = 1`, and positions `rₖ` with
`|rₖ - rₗ| ≥ c > 0` for `k ≠ l`. For integers `Z ≥ 1` put `Zₖ = zₖ Z`, `Rₖ = Z^{-1/3} rₖ` and
`N = Z` (neutrality). Then the nuclei stay separated on the Thomas–Fermi length scale,
`|Rₖ - Rₗ| ≥ c Z^{-1/3}`, and as `Z → ∞`
`E^Q_Z(zₖZ, Z^{-1/3}rₖ) = Z^{7/3} E^TF(1; zₖ, rₖ) + (q/4) ∑ₖ (zₖZ)² + o(Z²)`.
For `q = 2` the correction is `½ ∑ₖ Zₖ²`; for a neutral atom this reads
`E^Q(Z) = -c_TF Z^{7/3} + (q/4) Z² + o(Z²)`.

Sources: H. Siedentop and R. Weikard, *On the leading energy correction for the statistical
model of the atom: Interacting case*, Communications in Mathematical Physics 112 (1987),
no. 3, 471–490, https://doi.org/10.1007/bf01218487; V. Ja. Ivrii and I. M. Sigal,
*Asymptotics of the Ground State Energies of Large Coulomb Systems*, Annals of Mathematics 138
(1993), no. 2, 243–335, https://doi.org/10.2307/2946613. -/
public theorem_wanted scott_correction (q : ℕ) (hq : 1 ≤ q) (K : ℕ) (hK : 1 ≤ K)
    (z : Fin K → ℝ) (hz : ∀ k, 0 < z k) (hzsum : ∑ k, z k = 1) (r : Fin K → Position)
    (c : ℝ) (hc : 0 < c) (hsep : ∀ k l, k ≠ l → c ≤ dist (r k) (r l)) :
    (∀ Z : ℕ, 1 ≤ Z → ∀ k l, k ≠ l →
      c * (Z : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        dist ((Z : ℝ) ^ (-(1 / 3 : ℝ)) • r k) ((Z : ℝ) ^ (-(1 / 3 : ℝ)) • r l)) ∧
    Asymptotics.IsLittleO atTop
      (fun Z : ℕ =>
        clampedNucleiEnergy q Z (fun k => z k * Z) (fun k => (Z : ℝ) ^ (-(1 / 3 : ℝ)) • r k) -
          ((Z : ℝ) ^ (7 / 3 : ℝ) * thomasFermiEnergy q z r 1 +
            (q / 4 : ℝ) * ∑ k, (z k * Z) ^ 2))
      (fun Z : ℕ => (Z : ℝ) ^ 2)

end WantedExt.Chemistry.ElectronicStructure
