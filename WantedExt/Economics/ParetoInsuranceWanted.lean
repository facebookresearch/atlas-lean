/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Pareto optimal insurance with several insurers

A policyholder shares a loss with finitely many insurers. Each agent, the policyholder and
each insurer, evaluates a risk by a functional on `Lᵖ`, and a contract is a premium for each
insurer together with a splitting of the loss among the agents. The contract is feasible when
every insurer's evaluation of its own risk net of its premium is at most zero and the
policyholder's evaluation of its retained risk plus the premiums it pays is at most its
evaluation of the whole loss, and Pareto optimal when no feasible contract is at least as good
for every agent and better for one.

With every evaluation translation invariant and each insurer's nonnegative on nonnegative
risks, the Pareto optimal contracts are exactly the feasible contracts minimizing the sum of
the agents' evaluations of their own risks. That nonnegativity is not in the source's theorem,
whose proof needs it; without it the equivalence fails.

Agents are indexed by `Option ι`, the policyholder being `none`.

## References

* V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic approach*,
  European Journal of Operational Research 267(2):778–790, 2018, Sections 2 and 3,
  Theorem 3.1, https://doi.org/10.1016/j.ejor.2017.12.026.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Economics.ParetoInsuranceWanted

/-- **A contract.** For insurers indexed by `ι`, a premium for each insurer, `K.1 i`,
together with a risk for each agent, `K.2 a`, the agents being `Option ι` with `none` the
policyholder.

Source: V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach*, European Journal of Operational Research 267(2):778–790, 2018, Section 2,
https://doi.org/10.1016/j.ejor.2017.12.026. -/
def Contract {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ≥0∞) (ι : Type*) : Type _ :=
  (ι → ℝ) × (Option ι → Lp ℝ p P)

/-- **An admissible contract.** The premiums are nonnegative, every risk is nonnegative, and
the risks add up to the loss `X`.

Source: V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach*, European Journal of Operational Research 267(2):778–790, 2018, Section 2,
https://doi.org/10.1016/j.ejor.2017.12.026. -/
def Admissible {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    {ι : Type*} [Fintype ι] (X : Lp ℝ p P) (K : Contract P p ι) : Prop :=
  (∀ i, 0 ≤ K.1 i) ∧ (∀ a, 0 ≤ K.2 a) ∧ ∑ a : Option ι, K.2 a = X

/-- **What a contract is worth to an agent.** An insurer evaluates its own risk less its
premium; the policyholder evaluates its retained risk plus the premiums it pays.

Source: V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach*, European Journal of Operational Research 267(2):778–790, 2018, Sections 2 and 3,
https://doi.org/10.1016/j.ejor.2017.12.026. -/
noncomputable def contractValue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℝ≥0∞} {ι : Type*} [Fintype ι]
    (ρ : Option ι → Lp ℝ p P → ℝ) (K : Contract P p ι) : Option ι → ℝ
  | some i => ρ (some i) (K.2 (some i) - Lp.const p P (K.1 i))
  | none => ρ none (K.2 none + Lp.const p P (∑ i, K.1 i))

/-- **A feasible contract.** An admissible contract in which every insurer's value is at most
zero and the policyholder's value is at most its evaluation of the whole loss.

Source: V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach*, European Journal of Operational Research 267(2):778–790, 2018, Section 2,
condition (2.2), https://doi.org/10.1016/j.ejor.2017.12.026. -/
def Feasible {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {p : ℝ≥0∞}
    {ι : Type*} [Fintype ι] (ρ : Option ι → Lp ℝ p P → ℝ) (X : Lp ℝ p P)
    (K : Contract P p ι) : Prop :=
  Admissible X K ∧ (∀ i, contractValue ρ K (some i) ≤ 0) ∧ contractValue ρ K none ≤ ρ none X

/-- **A Pareto optimal contract.** A feasible contract such that no feasible contract gives
every agent a value at most its own and some agent a strictly smaller one.

Source: V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach*, European Journal of Operational Research 267(2):778–790, 2018, Section 3, the
definition of Pareto optimality, https://doi.org/10.1016/j.ejor.2017.12.026. -/
def ParetoOptimal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {p : ℝ≥0∞} {ι : Type*} [Fintype ι] (ρ : Option ι → Lp ℝ p P → ℝ) (X : Lp ℝ p P)
    (K : Contract P p ι) : Prop :=
  Feasible ρ X K ∧
    ¬ ∃ K' : Contract P p ι, Feasible ρ X K' ∧
      (∀ a, contractValue ρ K' a ≤ contractValue ρ K a) ∧
      ∃ a, contractValue ρ K' a < contractValue ρ K a

/-- **The total risk evaluation of a contract.** The sum over the agents of each one's
evaluation of its own risk, premiums left out.

Source: V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach*, European Journal of Operational Research 267(2):778–790, 2018, Section 3,
Theorem 3.1, https://doi.org/10.1016/j.ejor.2017.12.026. -/
noncomputable def totalRisk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    {ι : Type*} [Fintype ι] (ρ : Option ι → Lp ℝ p P → ℝ) (K : Contract P p ι) : ℝ :=
  ∑ a : Option ι, ρ a (K.2 a)

/-- **Translation invariance.** Adding a constant to a risk adds that constant to its
evaluation.

Source: V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach*, European Journal of Operational Research 267(2):778–790, 2018, Section 2,
property (P2), https://doi.org/10.1016/j.ejor.2017.12.026. -/
def TranslationInvariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {p : ℝ≥0∞} (ρ : Lp ℝ p P → ℝ) : Prop :=
  ∀ (Y : Lp ℝ p P) (m : ℝ), ρ (Y + Lp.const p P m) = ρ Y + m

/-- **Law invariance.** Two risks with the same law have the same evaluation.

Source: V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach*, European Journal of Operational Research 267(2):778–790, 2018, Section 2,
https://doi.org/10.1016/j.ejor.2017.12.026. -/
def LawInvariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    (ρ : Lp ℝ p P → ℝ) : Prop :=
  ∀ Y Z : Lp ℝ p P, P.map (Y : Ω → ℝ) = P.map (Z : Ω → ℝ) → ρ Y = ρ Z

/-- **Pareto optimal insurance with several insurers** (Asimit and Boonen 2018, Theorem 3.1,
with the hypothesis its proof needs).

A policyholder with loss `X`, nonnegative in `Lᵖ` for any exponent `p`, shares it with the
insurers `ι`, finitely many. Each agent evaluates risks by a functional `ρ a` on `Lᵖ` that is
law invariant, vanishes at zero and is translation invariant, and each insurer's functional is
nonnegative on nonnegative risks. A contract gives each insurer a nonnegative premium and each
agent a nonnegative risk, the risks adding up to `X`; it is feasible when each insurer's value,
its own risk less its premium, is at most zero and the policyholder's value, its retained risk
plus the premiums it pays, is at most `ρ none X`; and it is Pareto optimal when no feasible
contract gives every agent a value at most its own and some agent a strictly smaller one.

Conclusion: a contract is Pareto optimal exactly when it is feasible and no feasible contract
has a smaller total risk evaluation, the sum over the agents of each one's evaluation of its
own risk.

The hypothesis that each insurer's functional is nonnegative on nonnegative risks is not in
the source's Theorem 3.1, and the source does not prove the statement without it: its proof
builds premiums `ρ i (X i) - a i` and needs them nonnegative, and without the hypothesis a
Pareto optimal contract need not minimize the total risk evaluation. Of the source's three
properties of its risk functionals only translation invariance is used here: law invariance
(`_hLawInvariant`) and vanishing at zero (`_hZero`) are named with a leading underscore for
that reason, as is the nonnegativity of the loss (`_hX`), which an admissible contract already
forces. The finitely many insurers make the sums finite, and the probability law makes the
constants of `Lᵖ` available.

Source: V. Asimit and T. J. Boonen, *Insurance with multiple insurers: a game-theoretic
approach*, European Journal of Operational Research 267(2):778–790, 2018, Section 2
(property (P2), law invariance, the functional vanishing at zero, feasibility (2.2)) and
Section 3 (the definition of Pareto optimality and Theorem 3.1),
https://doi.org/10.1016/j.ejor.2017.12.026. -/
public theorem_wanted paretoOptimal_iff_minimizes_totalRisk
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    {ι : Type*} [Fintype ι] (ρ : Option ι → Lp ℝ p P → ℝ)
    (_hLawInvariant : ∀ a, LawInvariant (ρ a)) (_hZero : ∀ a, ρ a 0 = 0)
    (hTranslation : ∀ a, TranslationInvariant (ρ a))
    (hInsurerNonneg : ∀ (i : ι) (Y : Lp ℝ p P), 0 ≤ Y → 0 ≤ ρ (some i) Y)
    (X : Lp ℝ p P) (_hX : 0 ≤ X) (K : Contract P p ι) :
    ParetoOptimal ρ X K ↔
      Feasible ρ X K ∧ ∀ K' : Contract P p ι, Feasible ρ X K' → totalRisk ρ K ≤ totalRisk ρ K'

end WantedExt.Economics.ParetoInsuranceWanted
