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

namespace WantedExt.Biology.LineweaverBurkWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- For positive `V` and `KM`, the Michaelis–Menten rate is positive at every positive
substrate concentration and satisfies the Lineweaver–Burk double-reciprocal identity.
Its reciprocal-rate points are exactly the positive-abscissa points of the affine line.
The line has slope `m = KM / V`, vertical intercept `b = 1 / V`, and horizontal intercept
`a = -1 / KM`; each pair of these quantities recovers both parameters. The horizontal
intercept is on the extrapolated line, outside the positive-substrate graph.

Sources: J. E. Dowd and D. S. Riggs, "A comparison of estimates of Michaelis–Menten
kinetic constants from various linear transformations", Journal of Biological Chemistry
240(2) (1965), 863–869, Equations 1 and 1c; NC-IUB Panel on Enzyme Kinetics,
"Symbolism and terminology in enzyme kinetics, Recommendations 1981", European Journal
of Biochemistry 128 (1982), 281–291, Section 4.2, Equation (10). -/
public theorem_wanted lineweaverBurk (V KM : ℝ) (hV : 0 < V) (hKM : 0 < KM) :
    let m := KM / V
    let b := 1 / V
    let a := -1 / KM
    let line : ℝ → ℝ := fun x => b + m * x
    (∀ s : ℝ, 0 < s →
      0 < mmRate V KM s ∧ 1 / mmRate V KM s = b + m * (1 / s)) ∧
    (∀ x y : ℝ,
      (∃ s : ℝ, 0 < s ∧ x = 1 / s ∧ y = 1 / mmRate V KM s) ↔
        0 < x ∧ y = line x) ∧
    (∀ x₁ x₂ : ℝ, line x₂ - line x₁ = m * (x₂ - x₁)) ∧
    line 0 = b ∧
    (∀ x : ℝ, line x = 0 ↔ x = a) ∧
    (V = 1 / b ∧ KM = m / b) ∧
    (V = -1 / (m * a) ∧ KM = -1 / a) ∧
    (V = 1 / b ∧ KM = -1 / a)

end WantedExt.Biology.LineweaverBurkWanted
