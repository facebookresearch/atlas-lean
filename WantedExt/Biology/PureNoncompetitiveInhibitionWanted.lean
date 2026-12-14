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

namespace WantedExt.Biology.PureNoncompetitiveInhibitionWanted

open WantedExt.Biology.LinearMixedInhibitionWanted
open scoped ENNReal

/-- **Pure noncompetitive inhibition.** In the pure noncompetitive case `Kic = Kiu = Ki` with
`0 < Ki < ∞` of the linear mixed-inhibition rate law, with `V, Km > 0`, free substrate `s > 0`
and free inhibitor `i ≥ 0`: the apparent Michaelis constant is `Km`, the apparent limiting rate
is `V / (1 + i/Ki)`, and the rate is `(1 / (1 + i/Ki)) * (V*s / (Km + s))`, which is the rate
without inhibitor divided by `1 + i/Ki`. The case is mixed and not uncompetitive, and the
inhibitor divides the apparent specificity constant `V / Km` by the same factor `1 + i/Ki` as
the limiting rate.

Sources: NC-IUB Panel on Enzyme Kinetics, "Symbolism and terminology in enzyme kinetics,
Recommendations 1981", European Journal of Biochemistry 128 (1982), 281–291, Section 6.4,
Eqs. (21)–(22), https://iubmb.qmul.ac.uk/kinetics/ek4t6.html; A. Pesaresi, "Mixed and
non-competitive enzyme inhibition: underlying mechanisms and mechanistic irrelevance of the
formal two-site model", Journal of Enzyme Inhibition and Medicinal Chemistry 38(1) (2023),
2245168, Introduction, https://doi.org/10.1080/14756366.2023.2245168. -/
public theorem_wanted pureNoncompetitive_apparent_constants (V Km : ℝ) (Ki : ℝ≥0∞)
    (hV : 0 < V) (hKm : 0 < Km) (hKi : 0 < Ki) (hKi_lt : Ki < ⊤) (s i : ℝ) (hs : 0 < s)
    (hi : 0 ≤ i) :
    apparentKm Km Ki Ki i = Km ∧
    apparentV V Ki i = V / (1 + i / Ki.toReal) ∧
    linearMixedRate V Km Ki Ki s i = 1 / (1 + i / Ki.toReal) * (V * s / (Km + s)) ∧
    linearMixedRate V Km Ki Ki s i = linearMixedRate V Km Ki Ki s 0 / (1 + i / Ki.toReal) ∧
    IsPureNoncompetitive Ki Ki ∧ IsMixed Ki Ki ∧ ¬ IsUncompetitive Ki Ki ∧
    apparentV V Ki i / apparentKm Km Ki Ki i = V / Km / (1 + i / Ki.toReal)

end WantedExt.Biology.PureNoncompetitiveInhibitionWanted
