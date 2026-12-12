/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Universal σ-algebra and universally measurable maps (wanted)

The universal σ-algebra `U_X` of a Polish space `X`: the intersection, over all probability
measures `p` on the Borel σ-algebra `B_X`, of the completions `B_X(p)`; universally measurable
sets; and universally measurable maps `f : D → Y`, including `[-∞, ∞]`-valued maps, after
D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*
(§7.6, Definitions 7.18 and 7.20) and B. Bouchard and M. Nutz, *Arbitrage and duality in
nondominated discrete-time models* (§1.1).
-/

@[expose] public noncomputable section

open MeasureTheory

namespace WantedExt.MeasureTheory.UniversalSigmaAlgebraWanted

def completionSets (X : Type*) [MeasurableSpace X] (p : Measure X) : Set (Set X) :=
  {E | ∃ B M N : Set X, MeasurableSet B ∧ MeasurableSet M ∧ p M = 0 ∧ N ⊆ M ∧ E = B ∪ N}

/-- **Universal σ-algebra and universally measurable maps.** Let `X` be a Polish space — a
separable topological space whose topology is induced by a complete metric — with Borel
σ-algebra `B_X`, and let `P(X)` be the probability measures on `B_X`. The universal
σ-algebra is `U_X = ⋂ p ∈ P(X), B_X(p)`, where `B_X(p)` is the completion of `B_X` with
respect to `p`: the sets of the form `B ∪ N` with `B ∈ B_X` and `N ⊆ M` for some
`M ∈ B_X` with `p M = 0`. A set `E ∈ U_X` is called universally measurable. If `Y` is
another Polish space, `D ∈ U_X` and `f : D → Y`, then `f` is universally measurable if
`f⁻¹(B) ∈ U_X` for every `B ∈ B_Y` (with `f⁻¹(B)` read as its image in `X`). The same
definition applies to `[-∞, ∞]`-valued maps (with `Y` the extended reals and its Borel
σ-algebra). (D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete
Time Case*, Academic Press, 1978, §7.6 and Definitions 7.18 and 7.20; B. Bouchard and
M. Nutz, *Arbitrage and duality in nondominated discrete-time models*, Ann. Appl. Probab.
25(2):823–859, 2015, §1.1). -/
def_wanted universalSigmaAlgebra (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
    [TopologicalSpace.SeparableSpace Y] [TopologicalSpace.IsCompletelyMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    {q : Set (Set X) × ((D : Set X) → (D → Y) → Prop) //
      q.1 = {E | ∀ p : Measure X, IsProbabilityMeasure p → E ∈ completionSets X p} ∧
        ∀ (D : Set X) (f : D → Y),
          q.2 D f ↔
            (D ∈ q.1 ∧ ∀ B : Set Y, MeasurableSet B →
              Subtype.val '' (f ⁻¹' B) ∈ q.1)}

end WantedExt.MeasureTheory.UniversalSigmaAlgebraWanted
