/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.CumulativeEmissions

/-!
# Wanted: Pigouvian decentralization of the planner's emissions condition

In the cumulative-emissions climate–economy model, effective labour is `L̂ = e^((n+g)t)`
and aggregate output is `Q = L̂ q̂(k̂, E, T)`. Competitive firms take an emissions tax `τ`
as given; the emissions-dependent part of profit is `Q - τ * E`, so the firm's first-order
condition for emissions is `∂Q/∂E = τ`. With the tax `τ = λ_S e^((n+g)t) ĉ^η`, the firm's
condition holds if and only if `λ_S = ĉ^(-η) q̂ (φ - ϕE)`, the planner's condition from
part 1 of `MathlibExt.Economics.CumulativeEmissionsWanted.cumulativeEmissions_firstOrderConditions`.
Hence, along a path on which the planner's first-order conditions hold, this tax aligns the
firm's emissions choice with the planner's.

## References

* S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of
  general principles", _Journal of Environmental Economics and Management_ 96:108–129, 2019,
  Appendix A, `https://doi.org/10.1016/j.jeem.2019.04.003`.
-/

@[expose] public section

namespace WantedExt.Economics.CumulativeEmissionsPigouvianTaxWanted

open MathlibExt.Economics.CumulativeEmissionsWanted

/-- **The planner's emissions condition is decentralized by a Pigouvian tax.** At any time,
with consumption per effective worker `ĉ > 0`, emissions `E`, capital per effective worker
`k̂`, warming `T` and costate `λ_S` given, set the emissions tax to `τ = λ_S e^((n+g)t) ĉ^η`.
Then the firm's condition `∂Q/∂E = τ`, where `Q = e^((n+g)t) q̂(k̂, E, T)` is aggregate
output, holds if and only if `λ_S = ĉ^(-η) q̂ (φ - ϕE)`, the planner's condition from part 1
of `MathlibExt.Economics.CumulativeEmissionsWanted.cumulativeEmissions_firstOrderConditions`.

Source: S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search
of general principles", _Journal of Environmental Economics and Management_ 96:108–129, 2019,
Appendix A, `https://doi.org/10.1016/j.jeem.2019.04.003`. -/
public theorem_wanted cumulativeEmissions_pigouvianTaxDecentralization
    (f : ℝ → ℝ) (γ φ ϕ n g η chat E khat T lamS t : ℝ)
    (hchat : 0 < chat) :
    (deriv (fun e => Real.exp ((n + g) * t)
      * outputPerWorker f γ φ ϕ khat e T) E
        = lamS * Real.exp ((n + g) * t) * chat ^ η)
      ↔ lamS = chat ^ (-η)
        * outputPerWorker f γ φ ϕ khat E T * (φ - ϕ * E)

end WantedExt.Economics.CumulativeEmissionsPigouvianTaxWanted
