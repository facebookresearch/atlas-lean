/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.BiasedVoterStackedLattice

open Filter Topology
open Domains.Biology.CancerGenomics.BiasedVoterStackedLattice

@[expose] public section

namespace WantedExt.Biology.BiasedVoterSpeedWanted

/-- **Weak-selection speed of the biased voter model on stacked lattices.**
Let `w ≥ 1`. For every selective advantage `β > 0`, let `X β` be an asymptotic shape
of the biased voter model on `ℤ² × ℤ_w` started from a single mutant at the origin
(`IsAsymptoticShape`), and let its first-coordinate projection be `[-c β, c β]`.
Then `c β / (p_w √(π w β) / √(log (1 / β))) → 1` as `β → 0⁺`.
Here `p_w` is the probability of replacement within the dividing cell's layer:
`1` for `w = 1`, `4 / 5` for `w = 2`, and `2 / 3` for `w > 2` (`sameLayerProb`).
Equivalently the asymptote is `a_w / √(h(β))`, where `a_w = p_w √(π w)`
(`speedConstant`) and `h(β) = (1 / β) log (1 / β)` (`selectionScale`), by
`speedAsymptote_eq`. The thickness factor relative to one layer is `p_w √w`, by
`speedAsymptote_div_speedAsymptote_one`.

Source: Jasmine Foo, Einar Bjarki Gunnarsson, Kevin Leder and Kathleen Storey,
"Spread of premalignant mutant clones and cancer initiation in multilayered tissue",
arXiv:2007.03366 (2020), Section 2, Theorem 1 and Eqs. (4)–(6),
<https://doi.org/10.48550/arXiv.2007.03366>. -/
public theorem_wanted radius_asymptotics (w : ℕ) (hw : 1 ≤ w)
    (X : ℝ → Set (ℝ × ℝ)) (c : ℝ → ℝ)
    (hX : ∀ β, 0 < β → IsAsymptoticShape w β (X β))
    (hc : ∀ β, 0 < β → {a : ℝ | ∃ b, (a, b) ∈ X β} = Set.Icc (-c β) (c β)) :
    Tendsto (fun β ↦ c β / speedAsymptote w β) (𝓝[>] 0) (𝓝 1)

end WantedExt.Biology.BiasedVoterSpeedWanted
