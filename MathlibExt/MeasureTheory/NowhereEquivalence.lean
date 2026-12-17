/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.SymmDiff
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Nowhere equivalence of σ-algebras

A σ-algebra `F` carrying a measure `μ` is nowhere equivalent to a σ-algebra `m` when every set of
positive measure contains an `F`-measurable set that no trace of `m` on it matches up to a null
set: on no part of positive measure does `m` see all of `F`. He, Sun and Sun use the notion to
compare, in an economy with a continuum of agents, the σ-algebra on the set of agents with the one
that the agents' characteristics generate.

`MathlibExt.MeasureTheory.IsNowhereEquivalent μ m` states the condition for any measure `μ` and
any σ-algebra `m`. The wanted definition
`WantedExt.Economics.NowhereEquivalenceWanted.IsNowhereEquivalent` is this predicate: its
hypotheses that `μ` is a complete atomless probability measure and that `m ≤ F` keep the setting
of its source but do not enter the condition.

## References

- [W. He, X. Sun and Y. Sun, *Modeling infinitely many agents* (§3.1, Definition 1,
  p. 779)][he2017modeling]
-/

@[expose] public section

open MeasureTheory
open scoped symmDiff

namespace MathlibExt.MeasureTheory

/-- **Nowhere equivalence of σ-algebras for an arbitrary measure.**
Let $\mu$ be a measure on a measurable space $(\Omega, \mathcal F)$ and let $\mathcal G$ be a
σ-algebra on $\Omega$, not necessarily contained in $\mathcal F$. For $D \in \mathcal F$ let
$\mathcal G^D = \{D \cap D' : D' \in \mathcal G\}$ be the trace of $\mathcal G$ on $D$. Then
$\mathcal F$ is called nowhere equivalent to $\mathcal G$ with respect to $\mu$ when every
$D \in \mathcal F$ with $\mu(D) > 0$ contains a set $D_0 \in \mathcal F$ such that
$\mu(D_0 \triangle D_1) > 0$ for all $D_1 \in \mathcal G^D$, where $\triangle$ is the symmetric
difference and the measure of a set outside $\mathcal F$ is its outer measure. No property of
$\mu$ is assumed.

Source: introduced here, for the nowhere equivalence of [W. He, X. Sun and Y. Sun, *Modeling
infinitely many agents* (§3.1, Definition 1, p. 779)][he2017modeling], which is defined there for
a complete atomless probability measure and a sub-σ-algebra. -/
def IsNowhereEquivalent {Ω : Type*} {F : MeasurableSpace Ω} (μ : Measure[F] Ω)
    (m : MeasurableSpace Ω) : Prop :=
  ∀ D : Set Ω, MeasurableSet[F] D → 0 < μ D →
    ∃ D0 : Set Ω, MeasurableSet[F] D0 ∧ D0 ⊆ D ∧
      ∀ D1 : Set Ω, (∃ D' : Set Ω, MeasurableSet[m] D' ∧ D1 = D ∩ D') → 0 < μ (D0 ∆ D1)

end MathlibExt.MeasureTheory

namespace WantedExt.Economics.NowhereEquivalenceWanted

-- The trace `{D ∩ D' : D' ∈ m}` of the σ-algebra `m` on the set `D`, as a set of sets.
@[nolint docBlame]
def traceSets (Ω : Type*) (D : Set Ω) (m : MeasurableSpace Ω) : Set (Set Ω) :=
  {D1 | ∃ D' : Set Ω, MeasurableSet[m] D' ∧ D1 = D ∩ D'}

-- The setting's hypotheses are unused: `MathlibExt.MeasureTheory.IsNowhereEquivalent` drops them.
set_option linter.unusedVariables false in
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
@[nolint unusedArguments]
def IsNowhereEquivalent (Ω : Type*) {F : MeasurableSpace Ω} (μ : Measure[F] Ω)
    [IsProbabilityMeasure μ] [μ.IsComplete]
    (m : MeasurableSpace Ω) (hle : m ≤ F)
    (hatomless : ∀ A : Set Ω, MeasurableSet[F] A → 0 < μ A →
      ∃ B : Set Ω, B ⊆ A ∧ MeasurableSet[F] B ∧ 0 < μ B ∧ μ B < μ A) :
    { P : Prop // P ↔ ∀ D : Set Ω, MeasurableSet[F] D → 0 < μ D →
        ∃ D0 : Set Ω, MeasurableSet[F] D0 ∧ D0 ⊆ D ∧
          ∀ D1 ∈ traceSets Ω D m, 0 < μ (D0 ∆ D1) } :=
  ⟨MathlibExt.MeasureTheory.IsNowhereEquivalent μ m, Iff.rfl⟩

end WantedExt.Economics.NowhereEquivalenceWanted
