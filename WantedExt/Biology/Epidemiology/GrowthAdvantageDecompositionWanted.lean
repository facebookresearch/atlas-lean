/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Decomposition of a variant's growth advantage into transmissibility and immune evasion

Consider a resident (wild-type) variant with transmission rate `β > 0` in a
population where a fraction `S ∈ (0, 1]` is susceptible to it, and a new variant
whose intrinsic transmissibility is higher by a factor `1 + τ` (`τ > -1`) and
which evades a fraction `ε ∈ [0, 1]` of the protective immunity against the
resident variant. If both variants are removed at the same rate, the difference
of their per-capita net growth rates, the growth advantage, is
`ρ = (1 + τ) * β * (S + ε * (1 - S)) - β * S`. With generation time `D > 0`,
effective reproduction number `Rw = β * S * D` of the resident variant, and
immune fraction `Ω = 1 - S`, the normalized advantage satisfies
`ρ * D / Rw = (1 + τ) * (1 + ε * Ω / (1 - Ω)) - 1`, and for `Ω ∈ (0, 1)` this
can be solved for either mechanism given the other. For fixed `ρ > 0`, `D`,
`Rw` and `Ω ∈ (0, 1)`, immune evasion and the transmissibility increase trade
off: `ε` is strictly decreasing in `τ`, with the closed forms at `τ = 0` and
`ε = 0`; a pair is admissible (`ε ≤ 1`) exactly for
`1 + τ ≥ (1 - Ω) * (1 + ρ * D / Rw)`; and, when `1 + τ < 1 + ρ * D / Rw`, the evasion
needed to explain a fixed advantage strictly decreases as population immunity `Ω` increases.

The setup bound `ε ≤ 1` is not assumed: it is the left-hand side of the
admissibility equivalence. The normalized identity is stated for `S ∈ (0, 1]`;
the solved forms and consequences assume `0 < Ω`, hence `Ω ∈ (0, 1)`, as on the
page. The normalized identity and the solved forms assume no sign condition on
`ρ`; only the consequences assume `ρ > 0`, as on the page.

Sources: R. Viana et al., "Rapid epidemic expansion of the SARS-CoV-2 Omicron
variant in southern Africa", Nature 603 (2022), 679–686, Methods (growth
advantage and its relationship to transmissibility and immune evasion) and
Fig. 4, doi:10.1038/s41586-022-04411-y, PMCID: PMC8942855.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace WantedExt.Biology.Epidemiology.GrowthAdvantageDecompositionWanted

/-- **Decomposition of a variant's growth advantage into transmissibility and
immune evasion** (Viana et al. 2022, Methods and Fig. 4). For a resident variant
with transmission rate `β > 0` and susceptible fraction `S ∈ (0, 1]`, a new
variant with transmissibility factor `1 + τ` (`τ > -1`) and evasion fraction
`ε ≥ 0`, generation time `D > 0`, growth advantage
`ρ = (1 + τ) * β * (S + ε * (1 - S)) - β * S`, resident effective
reproduction number `Rw = β * S * D`, and immune fraction `Ω = 1 - S`: the
normalized identity `ρ * D / Rw = (1 + τ) * (1 + ε * Ω / (1 - Ω)) - 1` holds,
for `0 < Ω` both explicit solutions hold, and for `0 < Ω` with `ρ > 0` the
transmissibility–evasion tradeoff (`ε` strictly decreasing in `τ`), the closed
forms at `τ = 0` and `ε = 0`, the admissibility equivalence, and, for
`1 + τ < 1 + ρ * D / Rw`, the decrease of the required evasion in `Ω` hold.

Source: Viana et al. (2022), Methods and Fig. 4. -/
theorem_wanted growthAdvantage_decomposition (β S τ ε D ρ Rw Ω : ℝ)
    (hβ : 0 < β)
    (hS0 : 0 < S) (hS1 : S ≤ 1)
    (hτ : -1 < τ)
    (hε : 0 ≤ ε)
    (hD : 0 < D)
    (hρ : ρ = (1 + τ) * β * (S + ε * (1 - S)) - β * S)
    (hRw : Rw = β * S * D)
    (hΩ : Ω = 1 - S) :
    (ρ * D / Rw = (1 + τ) * (1 + ε * Ω / (1 - Ω)) - 1)
      ∧ (0 < Ω →
        (ε = (1 - Ω) / Ω * ((1 + ρ * D / Rw) / (1 + τ) - 1))
        ∧ (1 + τ = (1 + ρ * D / Rw) / (1 + ε * Ω / (1 - Ω)))
        ∧ (0 < ρ →
          StrictAntiOn
            (fun t : ℝ => (1 - Ω) / Ω * ((1 + ρ * D / Rw) / (1 + t) - 1))
            (Set.Ioi (-1))
          ∧ (τ = 0 → ε = (1 - Ω) * ρ * D / (Ω * Rw))
          ∧ (ε = 0 → τ = ρ * D / Rw)
          ∧ (ε ≤ 1 ↔ (1 - Ω) * (1 + ρ * D / Rw) ≤ 1 + τ)
          ∧ ((1 + τ < 1 + ρ * D / Rw) → StrictAntiOn
            (fun ω : ℝ => (1 - ω) / ω * ((1 + ρ * D / Rw) / (1 + τ) - 1))
            (Set.Ioo 0 1))))

end WantedExt.Biology.Epidemiology.GrowthAdvantageDecompositionWanted
