/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.BiasedVoterStackedLattice

/-!
# Shape theorem and weak-selection speed of the biased voter model on stacked lattices

Foo, Gunnarsson, Leder and Storey study the biased voter model on the stacked lattice
`ℤ² × ℤ_w` (`Domains.Biology.CancerGenomics.BiasedVoterStackedLattice`): type-1 cells divide at
rate `1 + β`, type-0 cells at rate `1`, and a daughter replaces a uniformly chosen neighbour. The
process `ξ` started from the single type-1 site `0` is specified by the martingale problem of its
generator (`IsBiasedVoterProcess`). For `w ≥ 1` and `β > 0`:

* `survival_and_shape`: the clone survives with probability `β / (1 + β)` (Eq. (1)), and there is
  an asymptotic shape `X ⊆ ℝ²` (`IsAsymptoticShape`: convex, with the symmetries of `ℤ²` fixing
  the origin, and almost surely on survival eventually sandwiched between `(1 - ε) t X` and
  `(1 + ε) t X` for every `ε ∈ (0, 1)`) whose projection on the first axis is a closed interval
  `[-c, c]`
  (Eqs. (4)–(5) and Section 6.11);
* `radius_asymptotics` (Theorem 1): for every family of asymptotic shapes `X(β)` with
  projections `[-c(β), c(β)]`, `c(β) / (p_w √(π w β) / √(log (1 / β))) → 1` as `β → 0⁺`.

The jump-chain probability `(1 + β) / (2 + β)` of the clone size, the minimal solution of the
ruin equations, the duality of the generator with branching coalescing random walks, `p_w` as the
fraction of same-layer neighbours and the elementary properties of the speed formula are proved
in `Domains.Biology.CancerGenomics.BiasedVoterStackedLattice`.

## References

* J. Foo, E. B. Gunnarsson, K. Leder and K. Storey, "Spread of premalignant mutant clones and
  cancer initiation in multilayered tissue", Ann. Appl. Probab., doi:10.1214/22-AAP1816,
  arXiv:2007.03366v2: Section 2 (Eqs. (1)–(6) and Theorem 1) and Section 6.11.
-/

open Filter Topology MeasureTheory
open scoped NNReal
open Domains.Biology.CancerGenomics.BiasedVoterStackedLattice

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.BiasedVoterStackedLatticeWanted

/-- **Survival probability and shape theorem of the biased voter model on stacked lattices.**
Let `w ≥ 1` and `β > 0`. Then:

1. **Survival.** For every probability space `(Ω, P)` with `Ω : Type`, every filtration `ℱ` and
   every biased voter process `ξ` on `ℤ² × ℤ_w` with selective advantage `β` started from the
   single type-1 site `0` (`IsBiasedVoterProcess w β P ℱ ξ {0}`), the event that `ξ t ω ≠ ∅` for
   every `t ≥ 0` has probability `β / (1 + β)`.
2. **Asymptotic shape.** There are a set `X ⊆ ℝ²` and a real `c` such that `X` is an asymptotic
   shape for `w` and `β` (`IsAsymptoticShape w β X`) and `{a : ∃ b, (a, b) ∈ X} = [-c, c]`.

Source: J. Foo, E. B. Gunnarsson, K. Leder and K. Storey, "Spread of premalignant mutant clones
and cancer initiation in multilayered tissue", arXiv:2007.03366v2, Section 2, Eqs. (1), (4) and
(5), and Section 6.11. -/
public theorem_wanted survival_and_shape (w : ℕ) (hw : 1 ≤ w) (β : ℝ) (hβ : 0 < β) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
        (ξ : ℝ≥0 → Ω → Set (Site w)), IsBiasedVoterProcess w β P ℱ ξ {0} →
        P {ω | ∀ t, ξ t ω ≠ ∅} = ENNReal.ofReal (β / (1 + β))) ∧
      ∃ (X : Set (ℝ × ℝ)) (c : ℝ), IsAsymptoticShape w β X ∧
        {a : ℝ | ∃ b, (a, b) ∈ X} = Set.Icc (-c) c

/-- **Weak-selection speed of the biased voter model on stacked lattices** (Theorem 1). Let
`w ≥ 1`, and for every `β > 0` let `X β ⊆ ℝ²` be an asymptotic shape of the biased voter model on
`ℤ² × ℤ_w` with selective advantage `β` (`IsAsymptoticShape w β (X β)`) whose projection on the
first axis is `[-c β, c β]`. Then `c β / (p_w √(π w β) / √(log (1 / β))) → 1` as `β → 0⁺`, where
`p_w` is `1` for `w = 1`, `4 / 5` for `w = 2` and `2 / 3` for `w > 2` (`sameLayerProb`), so
`c β ∼ a_w / √(h(β))` with `a_w = p_w √(π w)` and `h(β) = (1 / β) log (1 / β)`
(`speedAsymptote_eq`).

Source: J. Foo, E. B. Gunnarsson, K. Leder and K. Storey, "Spread of premalignant mutant clones
and cancer initiation in multilayered tissue", arXiv:2007.03366v2, Section 2, Theorem 1 with
Eqs. (4)–(6). -/
public theorem_wanted radius_asymptotics (w : ℕ) (hw : 1 ≤ w) (X : ℝ → Set (ℝ × ℝ))
    (c : ℝ → ℝ) (hX : ∀ β, 0 < β → IsAsymptoticShape w β (X β))
    (hc : ∀ β, 0 < β → {a : ℝ | ∃ b, (a, b) ∈ X β} = Set.Icc (-c β) (c β)) :
    Tendsto (fun β ↦ c β / speedAsymptote w β) (𝓝[>] 0) (𝓝 1)

end WantedExt.Biology.CancerGenomics.BiasedVoterStackedLatticeWanted
