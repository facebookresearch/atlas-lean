/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory
open scoped symmDiff

namespace WantedExt.Economics.NowhereEquivalenceWanted

def traceSets (Ω : Type*) (D : Set Ω) (m : MeasurableSpace Ω) : Set (Set Ω) :=
  {D1 | ∃ D' : Set Ω, MeasurableSet[m] D' ∧ D1 = D ∩ D'}

/-- **Nowhere equivalence of σ-algebras.**
Let `(Ω, F, P)` be a probability space (`μ : Measure[F] Ω`, `[IsProbabilityMeasure μ]`)
whose measure is complete (`[μ.IsComplete]`) and atomless in the sense that every
`F`-measurable set of positive measure has an `F`-measurable subset of strictly smaller
positive measure (`hatomless`), and let `G ⊆ F` be a sub-σ-algebra (`m : MeasurableSpace Ω`,
`hle : m ≤ F`). For `D ∈ F` write `G^D = {D ∩ D' : D' ∈ G}` (`traceSets`). Then `F` is
_nowhere equivalent_ to `G` if and only if, for every `D ∈ F` with `P(D) > 0`, there is a set
`D₀ ∈ F` with `D₀ ⊆ D` such that `P(D₀ △ D₁) > 0` for every `D₁ ∈ G^D`, where `△` is the
symmetric difference. Countable additivity of `P` is the type `μ`: every Mathlib
measure is countably additive.

Source: W. He, X. Sun and Y. Sun, "Modeling infinitely many agents", Theoretical Economics
12:771–815, 2017, https://doi.org/10.3982/TE1647, Section 3.1 (Definition 1) and Section 3.2
("Large economies": the large economy, Walrasian allocations, the closed graph property and
Theorem 1, with Remark 1). -/
def_wanted IsNowhereEquivalent (Ω : Type*) {F : MeasurableSpace Ω} (μ : Measure[F] Ω)
    [IsProbabilityMeasure μ] [μ.IsComplete]
    (m : MeasurableSpace Ω) (hle : m ≤ F)
    (hatomless : ∀ A : Set Ω, MeasurableSet[F] A → 0 < μ A →
      ∃ B : Set Ω, B ⊆ A ∧ MeasurableSet[F] B ∧ 0 < μ B ∧ μ B < μ A) :
    { P : Prop // P ↔ ∀ D : Set Ω, MeasurableSet[F] D → 0 < μ D →
        ∃ D0 : Set Ω, MeasurableSet[F] D0 ∧ D0 ⊆ D ∧
          ∀ D1 ∈ traceSets Ω D m, 0 < μ (D0 ∆ D1) }

end WantedExt.Economics.NowhereEquivalenceWanted
