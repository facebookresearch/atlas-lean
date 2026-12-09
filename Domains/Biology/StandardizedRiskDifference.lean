/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.RiskEffectCollapsibility
import Mathlib.Tactic.Ring

/-!
# A standardized risk difference averages stratum differences

For a nonnegative joint mass function `p e y g` of binary exposure `E`, response `Y` and recorded
marker `G` with total mass one and positive mass in every exposure–marker cell, the marker-first
risk `r g e` is the imported exposure-first `stratumRisk p e g`. For a target marker fraction
`w ∈ [0, 1]`, writing `d g = r g true - r g false` and standardizing both exposure arms to the
same target shares `R e = (1 - w) * r false e + w * r true e`, the standardized risk difference
satisfies `R true - R false = (1 - w) * d false + w * d true`. The mass, support and weight
hypotheses express the statistical setting; the equality itself is algebraic, proved by unfolding
the local definitions and linear arithmetic.

Sources: Hernán and Robins, *Causal Inference: What If*, January 2, 2025 text, §2.3
“Standardization” and Fine Point 4.2 “Transportability”, p. 50;
Huitfeldt, Stensrud and Suzuki, “On the collapsibility of measures of effect in the counterfactual
causal framework”, Emerging Themes in Epidemiology (2019), section “Risk difference”, Eq. (1)
(https://pmc.ncbi.nlm.nih.gov/articles/PMC6322247/), which gives the corresponding formula for
potential-outcome risks. The related absolute interaction contrast is defined by VanderWeele
and Knol (2014), *A Tutorial on Interaction*, §1.2, Eq. (2).
-/

@[expose] public section

namespace Domains.Biology.StandardizedRiskDifference

open WantedExt.Biology.StatisticalGenetics.OddsRatioCollapsibilityWanted

/-- **A standardized risk difference averages stratum differences.**
Let `p e y g` be a nonnegative joint mass function of binary exposure `E`, response `Y`,
and recorded marker `G`, with total mass one and positive mass in every exposure–marker cell.
The marker-first risk `r g e` is the imported exposure-first `stratumRisk p e g`.
For a target marker fraction `w ∈ [0, 1]`, write `d g = r g true - r g false` and
standardize both exposure arms to the same target shares,
`R e = (1 - w) * r false e + w * r true e`. Then
`R true - R false = (1 - w) * d false + w * d true`.

The mass, support, and weight hypotheses express the statistical setting; the equality itself
is algebraic. Independence of marker and exposure, constant stratum differences, and causal
exchangeability are not assumed. Standardizing observed risks alone does not establish a causal
effect in another population.

Sources: Hernán and Robins, *Causal Inference: What If*, January 2, 2025 text, §2.3
“Standardization” and Fine Point 4.2 “Transportability”, p. 50;
Huitfeldt, Stensrud and Suzuki, “On the collapsibility of measures of effect in the counterfactual
causal framework”, Emerging Themes in Epidemiology (2019), section “Risk difference”, Eq. (1)
(https://pmc.ncbi.nlm.nih.gov/articles/PMC6322247/), which gives the corresponding formula for
potential-outcome risks. The related absolute interaction contrast is defined by VanderWeele
and Knol (2014), *A Tutorial on Interaction*, §1.2, Eq. (2). -/
public theorem standardizedRiskDifference_eq_weighted_stratumRiskDifferences
    (p : Bool → Bool → Bool → ℝ) (hp : ∀ e y g, 0 ≤ p e y g)
    (hsum : ∑ e, ∑ y, ∑ g, p e y g = 1) (hpos : ∀ e g, 0 < massXZ p e g)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    let r := fun g e : Bool => stratumRisk p e g
    let d := fun g : Bool => r g true - r g false
    let R := fun e : Bool => (1 - w) * r false e + w * r true e
    R true - R false = (1 - w) * d false + w * d true := by
  -- The hypotheses describe the statistical setting; the identity itself is algebraic.
  have _ := hp
  have _ := hsum
  have _ := hpos
  have _ := hw0
  have _ := hw1
  dsimp only
  ring

end Domains.Biology.StandardizedRiskDifference
