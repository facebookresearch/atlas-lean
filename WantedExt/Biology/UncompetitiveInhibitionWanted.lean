/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.LinearMixedInhibitionWanted

@[expose] public section

namespace WantedExt.Biology.UncompetitiveInhibitionWanted

open WantedExt.Biology.LinearMixedInhibitionWanted
open scoped ENNReal

/-- **Uncompetitive inhibition.** In the uncompetitive case `Kic = ∞`, `0 < Kiu < ∞` of the linear
mixed-inhibition rate law, with `V, Km > 0` and free inhibitor `i ≥ 0`, write
`f = 1 + i / Kiu`. Then the rate is `V*s / (Km + s*f)` for every free substrate `s ≥ 0`, the
apparent limiting rate is `V / f` and the apparent Michaelis constant is `Km / f`, so their
ratio is `V / Km` whatever `i`; for `i > 0` the apparent Michaelis constant is less than `Km`.

Source: NC-IUB Panel on Enzyme Kinetics, "Symbolism and terminology in enzyme kinetics,
Recommendations 1981", European Journal of Biochemistry 128 (1982), 281–291, Section 6.4,
Eq. (22) and the uncompetitive inhibition constant `Kiu`,
https://iubmb.qmul.ac.uk/kinetics/ek4t6.html. -/
public theorem_wanted uncompetitive_apparent_constants (V Km : ℝ) (Kiu : ℝ≥0∞)
    (hV : 0 < V) (hKm : 0 < Km) (hKiu : 0 < Kiu) (hKiu_lt : Kiu < ⊤) (i : ℝ) (hi : 0 ≤ i) :
    (∀ s : ℝ, 0 ≤ s →
      linearMixedRate V Km ⊤ Kiu s i = V * s / (Km + s * (1 + i / Kiu.toReal))) ∧
    apparentV V Kiu i = V / (1 + i / Kiu.toReal) ∧
    apparentKm Km ⊤ Kiu i = Km / (1 + i / Kiu.toReal) ∧
    apparentV V Kiu i / apparentKm Km ⊤ Kiu i = V / Km ∧
    (0 < i → apparentKm Km ⊤ Kiu i < Km)

end WantedExt.Biology.UncompetitiveInhibitionWanted
