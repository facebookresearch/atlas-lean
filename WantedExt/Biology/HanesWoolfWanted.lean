/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten

@[expose] public section

namespace WantedExt.Biology.HanesWoolfWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- For positive `V` and `KM`, the Michaelis–Menten rate is positive at every positive
substrate concentration and satisfies the Hanes–Woolf identity
`s / v(s) = KM / V + s / V`. Its substrate-over-rate points are exactly the
positive-abscissa points of the affine line. The line has slope `m = 1 / V`,
vertical intercept `b = KM / V`, and horizontal intercept `a = -KM`. The slope
and intercept are, respectively, the intercept and slope of the Lineweaver–Burk
double-reciprocal line. The horizontal intercept is on the extrapolated line,
outside the positive-substrate graph.

Sources: J. E. Dowd and D. S. Riggs, "A comparison of estimates of Michaelis–Menten
kinetic constants from various linear transformations", Journal of Biological Chemistry
240(2) (1965), 863–869, Equation 1b; NC-IUB Panel on Enzyme Kinetics,
"Symbolism and terminology in enzyme kinetics, Recommendations 1981", European Journal
of Biochemistry 128 (1982), 281–291, Section 6.4; C. S. Hanes, "Studies on plant
amylases: the effect of starch concentration upon the velocity of hydrolysis by the
amylase of germinated barley", Biochemical Journal 26(5) (1932), 1406–1421
(history only). -/
public theorem_wanted hanesWoolf (V KM : ℝ) (hV : 0 < V) (hKM : 0 < KM) :
    let m := 1 / V
    let b := KM / V
    let a := -KM
    let line : ℝ → ℝ := fun x => b + m * x
    (∀ s : ℝ, 0 < s →
      0 < mmRate V KM s ∧ s / mmRate V KM s = b + m * s) ∧
    (∀ x y : ℝ,
      (∃ s : ℝ, 0 < s ∧ x = s ∧ y = s / mmRate V KM s) ↔
        0 < x ∧ y = line x) ∧
    (∀ x₁ x₂ : ℝ, line x₂ - line x₁ = m * (x₂ - x₁)) ∧
    line 0 = b ∧
    (∀ x : ℝ, line x = 0 ↔ x = a) ∧
    (∀ s : ℝ, 0 < s → 1 / mmRate V KM s = m + b * (1 / s))

end WantedExt.Biology.HanesWoolfWanted
