/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Economics.MelitzIndustryEquilibriumWanted

noncomputable def cesDemandShift (X P σ : ℝ) : ℝ :=
  X * P ^ (σ - 1)

noncomputable def cesDemand (A σ p : ℝ) : ℝ :=
  A * p ^ (-σ)

noncomputable def melitzProfitShift (σ w A : ℝ) : ℝ :=
  (σ - 1) ^ (σ - 1) / σ ^ σ * w ^ (1 - σ) * A

noncomputable def melitzLabor (f q φ : ℝ) : ℝ :=
  f + q / φ

noncomputable def melitzPrice (σ w φ : ℝ) : ℝ :=
  σ / (σ - 1) * (w / φ)

noncomputable def melitzProfit (B w f σ φ : ℝ) : ℝ :=
  B * φ ^ (σ - 1) - w * f

/-- **Industry equilibrium with heterogeneous firms (Melitz model).** One monopolistically
competitive sector has composite-input unit cost `w > 0` and consumer spending `X > 0`.
Varieties enter a CES aggregate with elasticity of substitution `σ > 1`; a variety
priced `p` faces demand `q = A * p ^ (-σ)` with `A = X * P ^ (σ - 1)`, and each firm of
measure zero takes `A` as given.

A firm with productivity `φ > 0` needs `f + q / φ` input units to produce `q` units,
with fixed cost `f > 0`; it charges `p φ = σ / (σ - 1) * (w / φ)` and earns
`π φ = B * φ ^ (σ - 1) - w * f` with
`B = (σ - 1) ^ (σ - 1) / σ ^ σ * w ^ (1 - σ) * A`, equal to revenue minus input cost
`p φ * q φ - w * (f + q φ / φ)` at the charged price and the demanded quantity.

A competitive fringe of potential entrants may pay a sunk cost of `fE > 0` input units;
an entrant draws productivity from the probability distribution `G` with density `g` on
`(0, ∞)`, with finite moment `∫ φ ^ (σ - 1) ∂G` (the page's finiteness condition, under
which the chapter's limit argument holds), and produces if and only if its profit is
nonnegative.

An industry equilibrium is a survival cutoff `φstar`, entrant mass `ME`, active firm
mass `M`, input supply `L`, aggregate revenue `R` and aggregate profit `Prof`
satisfying all of: the firm-behavior identity above for every `φ > 0`; the zero-profit
condition `B * φstar ^ (σ - 1) = w * f`; free entry
`∫ φ in Ici φstar, π φ ∂G = w * fE`; selection
(`φstar ≤ φ ↔ 0 ≤ π φ` for `φ > 0`); the CES price-index equation
`P ^ (1 - σ) = ME * ∫ φ in Ici φstar, p φ ^ (1 - σ) ∂G`; the active-mass equation
`M = (1 - G.real (Iio φstar)) * ME`; aggregate revenue
`R = ME * ∫ φ in Ici φstar, p φ * q φ ∂G` and aggregate profit
`Prof = ME * ∫ φ in Ici φstar, π φ ∂G`; the revenue-expenditure identity `R = X`; and
factor-market clearing `L = (R - Prof) / w + ME * fE`.

The domain conditions `P > 0`, `φstar > 0` and `ME ≥ 0` are not stated on the page;
they are the source's standard domain conditions (a positive price index, a cutoff
productivity level, a mass of entrants). The identity `R = X` is the source's
revenue-expenditure identity for the single sector.

Source: M. J. Melitz and S. J. Redding, "Heterogeneous firms and trade", in G. Gopinath,
E. Helpman and K. Rogoff (eds.), Handbook of International Economics, Vol. 4, Elsevier,
2014, pp. 1-54, https://doi.org/10.1016/B978-0-444-54314-1.00001-X, Section 3
(preferences (1)-(2), technology, firm behavior, entry and exit with the zero-profit
condition (3) and free entry (4)) and Section 4.1 (the mass of active firms and
factor-market clearing). The model stated here is the survey chapter's restatement, not
the original definitions of Melitz (2003), https://doi.org/10.1111/1468-0262.00467. -/
def_wanted melitzIndustryEquilibrium
    (σ w X P f fE : ℝ)
    (hσ : 1 < σ) (hw : 0 < w) (hX : 0 < X) (hP : 0 < P)
    (hf : 0 < f) (hfE : 0 < fE)
    (G : Measure ℝ) [IsProbabilityMeasure G]
    (g : ℝ → ℝ≥0∞)
    (hG : G = volume.withDensity g)
    (hg : ∀ φ : ℝ, φ ≤ 0 → g φ = 0)
    (hmoment : Integrable (fun φ : ℝ => φ ^ (σ - 1)) G)
    (φstar ME M L R Prof : ℝ)
    (hφ : 0 < φstar) (hME : 0 ≤ ME) :
    { isEq : Prop //
      isEq ↔
        (∀ φ ∈ Set.Ioi 0,
          melitzProfit (melitzProfitShift σ w (cesDemandShift X P σ)) w f σ φ =
            melitzPrice σ w φ *
                cesDemand (cesDemandShift X P σ) σ (melitzPrice σ w φ) -
              w * melitzLabor f
                (cesDemand (cesDemandShift X P σ) σ (melitzPrice σ w φ)) φ) ∧
        (melitzProfitShift σ w (cesDemandShift X P σ) * φstar ^ (σ - 1) = w * f) ∧
        ((∫ φ in Set.Ici φstar,
          melitzProfit (melitzProfitShift σ w (cesDemandShift X P σ)) w f σ φ ∂G) =
          w * fE) ∧
        (∀ φ ∈ Set.Ioi 0,
          (φstar ≤ φ ↔
            0 ≤ melitzProfit (melitzProfitShift σ w (cesDemandShift X P σ))
              w f σ φ)) ∧
        (P ^ (1 - σ) =
          ME * ∫ φ in Set.Ici φstar, (melitzPrice σ w φ) ^ (1 - σ) ∂G) ∧
        (M = (1 - G.real (Set.Iio φstar)) * ME) ∧
        (R = ME * ∫ φ in Set.Ici φstar,
          (melitzPrice σ w φ *
            cesDemand (cesDemandShift X P σ) σ (melitzPrice σ w φ)) ∂G) ∧
        (Prof = ME * ∫ φ in Set.Ici φstar,
          melitzProfit (melitzProfitShift σ w (cesDemandShift X P σ)) w f σ φ ∂G) ∧
        (R = X) ∧
        (L = (R - Prof) / w + ME * fE) }

end WantedExt.Economics.MelitzIndustryEquilibriumWanted
