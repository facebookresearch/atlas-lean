/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Gravity model of commuting flows

Municipalities (or other spatial units) `i` have resident populations `Nᵢ > 0` and pairwise
distances `dᵢⱼ > 0` for `j ≠ i` (self-distances `dᵢᵢ` are unrestricted). The gravity model
specifies the expected commuting flow from `i` to `j ≠ i` as `Tᵢⱼ = θ Nᵢ^τf Nⱼ^τt / dᵢⱼ^ρ`,
with proportionality constant `θ > 0`, exponents `τf, τt ≥ 0` tuning the dependence on donor
and recipient sizes, and distance exponent `ρ > 0`. The probability that a commuter resident
in `i` works or studies in `j` is then `Tᵢⱼ / ∑_{l ≠ i} Tᵢₗ`. Fitted to Italian census
commuting data, `τf = 0.28`, `τt = 0.66` and `ρ = 2.95` (Ajelli et al. 2010, Eq. (1)); an
exponential distance decay `e^(-dᵢⱼ/r)` is a common alternative.

Recorded here: the log-linear form of the flows, the destination-choice probabilities with
their independence from `θ` and `τf`, the factored total outflow from `i`, and the symmetry
criterion (`Tᵢⱼ = Tⱼᵢ` for all pairs `i ≠ j` if and only if `τf = τt`, provided distances are
symmetric and at least two populations differ). Distance symmetry, a standard hypothesis of
the source setting, is made explicit only as a premise of the symmetry criterion; the
log-linear, destination-choice and total-outflow conclusions assume neither it nor
population heterogeneity, and no inhabitation hypothesis is needed. The fitted exponent
values and the exponential-decay alternative are empirical context and are not formalized.

Sources: M. Ajelli, B. Gonçalves, D. Balcan, V. Colizza, H. Hu, J. J. Ramasco, S. Merler and
A. Vespignani, "Comparing large-scale computational approaches to epidemic modeling:
agent-based versus structured metapopulation models", BMC Infect. Dis. 10 (2010) 190,
doi:10.1186/1471-2334-10-190, Eq. (1); D. Balcan, V. Colizza, B. Gonçalves, H. Hu,
J. J. Ramasco and A. Vespignani, "Multiscale mobility networks and the spatial spreading of
infectious diseases", Proc. Natl. Acad. Sci. USA 106 (2009) 21484–21489,
doi:10.1073/pnas.0906910106.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace WantedExt.Biology.GravityCommutingFlowWanted

/-- **Gravity commuting flow.** The expected commuting flow `Tᵢⱼ = θ Nᵢ^τf Nⱼ^τt / dᵢⱼ^ρ`
from spatial unit `i` to spatial unit `j`, with resident populations `N`, pairwise distances
`d`, proportionality constant `θ`, donor and recipient size exponents `τf`, `τt`, and distance
exponent `ρ`. Defined for all real inputs: `xʸ` is the real power (`exp(y log x)` for `x > 0`,
`0ʸ = 0` for `y ≠ 0` and `0⁰ = 1`, `exp(y log |x|) cos(πy)` for `x < 0`), and a quotient by `0`
is `0`. Ajelli et al. (2010), Eq. (1), use this form for two municipalities `i ≠ j` with `Nᵢ`,
`Nⱼ` residents at distance `dᵢⱼ`, a proportionality constant `θ` and fitted `τf = 0.28`,
`τt = 0.66`, `ρ = 2.95`. -/
noncomputable def gravityFlow {ι : Type*} (N : ι → ℝ) (d : ι → ι → ℝ) (θ τf τt ρ : ℝ)
    (i j : ι) : ℝ :=
  θ * (N i ^ τf) * (N j ^ τt) / ((d i j) ^ ρ)

/-- **Destination-choice probability.** The quotient `Tᵢⱼ / ∑_{l ≠ i} Tᵢₗ` of the gravity flow
from `i` to `j` by the total outflow from `i` over all other units of a finite set of units. It
is read as the probability that a commuter resident in `i` works or studies in `j` for distinct
units with positive populations and distances (the setting of Ajelli et al. (2010), Eq. (1));
for `j = i`, other inputs, or a zero total outflow it is only the quotient, with `x / 0 = 0`. -/
noncomputable def destChoiceProb {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℝ)
    (d : ι → ι → ℝ) (θ τf τt ρ : ℝ) (i j : ι) : ℝ :=
  gravityFlow N d θ τf τt ρ i j /
    ∑ l ∈ Finset.univ.filter (· ≠ i), gravityFlow N d θ τf τt ρ i l

/-- **Gravity model of commuting flows.** Let spatial units have resident populations `Nᵢ > 0`
and pairwise distances `dᵢⱼ > 0` for `j ≠ i`, with `θ > 0`, `τf, τt ≥ 0` and `ρ > 0`. Then the
gravity flows `Tᵢⱼ = θ Nᵢ^τf Nⱼ^τt / dᵢⱼ^ρ` satisfy: (1) the log-linear form
`log Tᵢⱼ = log θ + τf log Nᵢ + τt log Nⱼ - ρ log dᵢⱼ` for `j ≠ i` (as background, not part of
the statement: this lets the parameters be estimated by regression of log flows on log
populations and log distances); (2) for `j ≠ i`, the destination-choice probabilities
`Tᵢⱼ / ∑_{l ≠ i} Tᵢₗ` equal the `θ`- and `τf`-free ratio
`(Nⱼ^τt dᵢⱼ^{-ρ}) / ∑_{l ≠ i} Nₗ^τt dᵢₗ^{-ρ}`, while the total outflow from `i` is
`θ Nᵢ^τf ∑_{l ≠ i} Nₗ^τt dᵢₗ^{-ρ}`; (3) flows are symmetric (`Tᵢⱼ = Tⱼᵢ` for all pairs
`i ≠ j`) if and only if `τf = τt`, under the additional premises, scoped to this conclusion
only, that distances are symmetric and at least two populations differ.

Sources: Ajelli et al. (2010), Eq. (1); Balcan et al. (2009). -/
public theorem_wanted gravityCommutingFlow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → ℝ) (d : ι → ι → ℝ) (θ τf τt ρ : ℝ)
    (hN : ∀ i, 0 < N i) (hd : ∀ i j, i ≠ j → 0 < d i j)
    (hθ : 0 < θ) (hτf : 0 ≤ τf) (hτt : 0 ≤ τt) (hρ : 0 < ρ) :
    (∀ i j, i ≠ j → Real.log (gravityFlow N d θ τf τt ρ i j)
      = Real.log θ + τf * Real.log (N i) + τt * Real.log (N j) - ρ * Real.log (d i j))
    ∧ (∀ i j, i ≠ j → destChoiceProb N d θ τf τt ρ i j
        = ((N j ^ τt) * ((d i j) ^ (-ρ)))
          / (∑ l ∈ Finset.univ.filter (· ≠ i), (N l ^ τt) * ((d i l) ^ (-ρ))))
    ∧ (∀ i, (∑ l ∈ Finset.univ.filter (· ≠ i), gravityFlow N d θ τf τt ρ i l)
        = θ * (N i ^ τf)
          * (∑ l ∈ Finset.univ.filter (· ≠ i), (N l ^ τt) * ((d i l) ^ (-ρ))))
    ∧ ((∀ i j, d i j = d j i) → (∃ a b, N a ≠ N b) →
        ((∀ i j, i ≠ j → gravityFlow N d θ τf τt ρ i j = gravityFlow N d θ τf τt ρ j i)
          ↔ τf = τt))

end WantedExt.Biology.GravityCommutingFlowWanted
