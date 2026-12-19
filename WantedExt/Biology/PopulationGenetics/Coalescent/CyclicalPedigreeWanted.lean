/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.CyclicalPedigreeStationary
public import Domains.Biology.PopulationGenetics.CyclicalPedigreeSurvival
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Giant strongly connected component of Wakeley's cyclical pedigree

Blath, Kadow and Ortgiese's giant component theorem and its stationary-distribution corollary.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Domains.Biology.PopulationGenetics.CyclicalPedigree

/-- **Giant strongly connected component of Wakeley's cyclical pedigree.** Let `x` be the
survival probability of the Galton–Watson tree with Poisson(2) offspring, so
`1 - x = exp (-2x)`. Under the independent uniform law on the two parent slots per vertex,
for every `ε > 0`, with probability tending to one, there is a unique largest strongly
connected component `S` with `||S|/N - x| < ε`. No edge leaves `S`, and from every vertex
outside `S` there is a directed path into `S` of length at most
`(1 + ε) log(log N) / log 2`. The number of vertices reachable from any outside vertex
without passing through `S`, and the size of any other strongly connected component, are
both at most `(1 + ε) (2 / (-log (4x(1-x)))) log N`. The random walk that picks either slot
with probability `1/2` has a unique stationary distribution, supported on `S`, by
`Pedigree.stationary_of_closed_component`. The second-largest-component bound follows from
the outside reachability bound by `Pedigree.other_component_card_le`.

Here `N = n + 1` indexes positive sizes; the real logarithm's value at zero only affects
small sizes. An upper bound with multiplicative factor `1 + o(1)` with high probability
is expressed by requiring the event for every fixed positive slack `ε`.

Source: J. Blath, S. Kadow and M. Ortgiese, *The largest strongly connected component in the
cyclical pedigree model of Wakeley et al.*, Theor. Popul. Biol. 98 (2014), 28–37,
arXiv:1405.7276, Theorem 3.1 and Corollary 3.3 of the preprint. -/
theorem_wanted tendsto_giantComponent (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      let N : ℝ := (n + 1 : ℕ)
      let x := survivalProbability
      let entranceBound := (1 + ε) * Real.log (Real.log N) / Real.log 2
      let outsideBound := (1 + ε) * (2 / (-Real.log (4 * x * (1 - x)))) * Real.log N
      law (n + 1) {p | ∃ S : Set (Fin (n + 1)),
        p.IsComponent S ∧ |(S.ncard : ℝ) / N - x| < ε ∧ p.IsClosed S ∧
        (∀ v ∉ S, (∃ w ∈ S, ∃ k : ℕ, (k : ℝ) ≤ entranceBound ∧ p.reachesWithin v w k) ∧
          ((p.reachableOutside S v).ncard : ℝ) ≤ outsideBound) ∧
        (∀ T : Set (Fin (n + 1)), p.IsComponent T → T ≠ S →
          T.ncard < S.ncard ∧ (T.ncard : ℝ) ≤ outsideBound) ∧
        ∃ π : Fin (n + 1) → ℝ, p.IsStationary π ∧ (∀ v ∉ S, π v = 0) ∧
          ∀ ρ, p.IsStationary ρ → ρ = π}) atTop (𝓝 1)

end Domains.Biology.PopulationGenetics.CyclicalPedigree
