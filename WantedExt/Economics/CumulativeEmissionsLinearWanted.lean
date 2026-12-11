/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Domains.Economics.CumulativeEmissions

@[expose] public section

namespace WantedExt.Economics.CumulativeEmissionsLinearWanted

/-- **Reduction to a linear equation for cumulative emissions.**

With `r = ρ - n + (η - 1) * g`, on an interval where
`λ_S = ĉ ^ (-η) * q̂ * (φ - ϕ * E)` and `deriv λ_S = r * λ_S - ε * ζ * λ_T` hold,
with `ĉ`, `q̂`, `E` differentiable and `ĉ, q̂ > 0`, and `ρ - n + ε > 0`:
under (A1) `λ_T = ĉ ^ (-η) * q̂ * γ * T / (ρ - n + ε)`,
`-ϕ * deriv E = (r + η * (deriv ĉ / ĉ) - deriv q̂ / q̂) * (φ - ϕ * E)
- ε * ζ * γ * T / (ρ - n + ε)`; further under (BG)
`deriv ĉ / ĉ = deriv q̂ / q̂ = g̃ - g`,
`deriv E = a * (E - φ / ϕ) + ε * ζ * γ * T / ((ρ - n + ε) * ϕ)` with
`a = ρ - n + (η - 1) * g̃`; further under (A2) `T = ε / (ε + ϑ) * ζ * S`
with `-ε < ϑ`, `b = ε ^ 2 * ζ ^ 2 * γ / ((ρ - n + ε) * (ε + ϑ) * ϕ) > 0`,
`deriv E = a * (E - φ / ϕ) + b * S`, and with `E = deriv S`,
`deriv (deriv S) = a * deriv S + b * S - c` with `c = a * (φ / ϕ)`.
The hypotheses (A1), (A2) and (BG) are approximations in the source, taken here
as exact; nothing asserts they hold along an optimal path or are mutually
consistent.

Source: S. Dietz and F. Venmans, "Cumulative carbon emissions and economic
policy: in search of general principles", Journal of Environmental Economics and
Management 96:108–129, 2019, https://doi.org/10.1016/j.jeem.2019.04.003;
Section 2 (balanced growth and (11)), and Section 3, Assumptions 1 and 2 and
equations (16)–(24), pp. 114–115. -/
public theorem_wanted cumulativeEmissions_linearEquation
    (ε ζ γ φ ϕ n g ρ η ϑ gtilde lo hi : ℝ)
    (chat qhat E S T lamS lamT : ℝ → ℝ)
    (hε : 0 < ε) (hζ : 0 < ζ) (hγ : 0 < γ) (hϕ : 0 < ϕ)
    (hρnε : 0 < ρ - n + ε)
    (hlohi : lo < hi)
    (hchat : DifferentiableOn ℝ chat (Set.Ioo lo hi))
    (hqhat : DifferentiableOn ℝ qhat (Set.Ioo lo hi))
    (hE : DifferentiableOn ℝ E (Set.Ioo lo hi))
    (hcpos : ∀ t ∈ Set.Ioo lo hi, 0 < chat t)
    (hqpos : ∀ t ∈ Set.Ioo lo hi, 0 < qhat t)
    (hlamS_eq : ∀ t ∈ Set.Ioo lo hi,
      lamS t = chat t ^ (-η) * qhat t * (φ - ϕ * E t))
    (hlamS_dot : ∀ t ∈ Set.Ioo lo hi,
      deriv lamS t
        = MathlibExt.Economics.CumulativeEmissionsWanted.effectiveDiscount ρ n η g
          * lamS t - ε * ζ * lamT t)
    (hSEq : ∀ t ∈ Set.Ioo lo hi, deriv S t = E t)
    : ((∀ t ∈ Set.Ioo lo hi,
          lamT t = chat t ^ (-η) * qhat t * γ * T t / (ρ - n + ε)) →
        ∀ t ∈ Set.Ioo lo hi,
          -ϕ * deriv E t
            = (MathlibExt.Economics.CumulativeEmissionsWanted.effectiveDiscount ρ n η g
                + η * (deriv chat t / chat t) - deriv qhat t / qhat t)
              * (φ - ϕ * E t) - ε * ζ * γ * T t / (ρ - n + ε))
      ∧ (((∀ t ∈ Set.Ioo lo hi,
            lamT t = chat t ^ (-η) * qhat t * γ * T t / (ρ - n + ε))
          ∧ (∀ t ∈ Set.Ioo lo hi,
            deriv chat t / chat t = gtilde - g
              ∧ deriv qhat t / qhat t = gtilde - g)) →
        ∀ t ∈ Set.Ioo lo hi,
          deriv E t = (ρ - n + (η - 1) * gtilde) * (E t - φ / ϕ)
            + ε * ζ * γ * T t / ((ρ - n + ε) * ϕ))
      ∧ (((∀ t ∈ Set.Ioo lo hi,
            lamT t = chat t ^ (-η) * qhat t * γ * T t / (ρ - n + ε))
          ∧ (-ε < ϑ ∧ ∀ t ∈ Set.Ioo lo hi,
            T t = ε / (ε + ϑ) * ζ * S t)
          ∧ (∀ t ∈ Set.Ioo lo hi,
            deriv chat t / chat t = gtilde - g
              ∧ deriv qhat t / qhat t = gtilde - g)) →
        0 < ε ^ 2 * ζ ^ 2 * γ / ((ρ - n + ε) * (ε + ϑ) * ϕ)
          ∧ (∀ t ∈ Set.Ioo lo hi,
            deriv E t = (ρ - n + (η - 1) * gtilde) * (E t - φ / ϕ)
              + ε ^ 2 * ζ ^ 2 * γ / ((ρ - n + ε) * (ε + ϑ) * ϕ) * S t)
          ∧ (∀ t ∈ Set.Ioo lo hi,
            deriv (deriv S) t = (ρ - n + (η - 1) * gtilde) * deriv S t
              + ε ^ 2 * ζ ^ 2 * γ / ((ρ - n + ε) * (ε + ϑ) * ϕ) * S t
              - (ρ - n + (η - 1) * gtilde) * (φ / ϕ)))

end WantedExt.Economics.CumulativeEmissionsLinearWanted
