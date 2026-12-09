/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.PACLearning.Occam
public import CSLibExt.MachineLearning.PACLearning.UniformBooleanExamples
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

namespace Cslib.LabellingMapInversionWanted

open MeasureTheory Cslib.MachineLearning.PACLearning
open scoped ENNReal NNReal

/-- Probability of an event after drawing a target key from `ρ`, sampling `m` independent
uniform inputs, and applying `I` to the sample labelled by that target. On the finite key
space, `PMF.toOuterMeasure` assigns each event the sum of its key probabilities. -/
noncomputable def inversionEventProbability {κ : Type*} [Fintype κ] {n m : ℕ}
    (F : κ → (Fin n → Bool) → Bool)
    (I : LabeledSample (Fin n → Bool) Bool m → PMF κ) (ρ : PMF κ)
    (event : κ → (Fin m → Fin n → Bool) → κ → Prop) : ℝ≥0∞ :=
  ∑ K, ρ K * ∫⁻ s : Fin m → Fin n → Bool,
    (I fun i => (s i, F K (s i))).toOuterMeasure {K' | event K s K'}
      ∂(Measure.pi fun _ : Fin m =>
        Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool)))

/-- **Learning by inverting the labelling map (Occam form).** For a finite keyed Boolean
family `F` and any randomized inverter `I`, the probability that its returned hypothesis has
uniform prediction error above `ε ≥ 0` is at most its sample-inconsistency probability plus
`|κ| (1 - ε)^m`. If `δ > 0` and `log |κ| + log (1 / δ) ≤ ε m`, the latter term can be replaced
by `δ`. Both bounds hold for every prior `ρ`; `ρ = PMF.pure K` gives the fixed-target bounds.
There is no running-time or consistency assumption on `I`, and `F` need not be injective.

Subtraction is truncated in `ℝ≥0∞`, as in `pi_exists_bad_consistent_le`: it agrees with the
usual expression for `ε ≤ 1` and preserves the statement for all nonnegative thresholds.
The positivity of `δ` is the domain condition for the logarithmic refinement. The final
conjunct records the deterministic instance using the existing `LearnsUniformExamples` API:
a uniform inconsistency bound `η` gives failure bound `η + |κ| (1 - ε)^m`.

The inequality is derived here by applying the finite-class Occam bound
`pi_exists_bad_consistent_le` to the inverter's output; it is not credited to a theorem of the
background sources. Background: Avrim Blum, Merrick Furst, Michael Kearns and Richard J.
Lipton, "Cryptographic Primitives Based on Hard Learning Problems", CRYPTO 1993; Russell
Impagliazzo and Leonid A. Levin, "No Better Ways to Generate Hard NP Instances than Picking
Uniformly at Random", FOCS 1990, §5, Lemma 1 and Proposition 1, which estimate preimage mass
under a computational inversion hypothesis. -/
theorem_wanted labelling_map_inverter_learns_wanted {κ : Type*} [Fintype κ] (n m : ℕ)
    (F : κ → (Fin n → Bool) → Bool)
    (I : LabeledSample (Fin n → Bool) Bool m → PMF κ) (ρ : PMF κ) (ε : ℝ≥0) :
    let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))
    let bad : κ → (Fin m → Fin n → Bool) → κ → Prop :=
      fun K _ K' => (ε : ℝ≥0∞) < trueError μ (F K) (F K')
    let inconsistent : κ → (Fin m → Fin n → Bool) → κ → Prop :=
      fun K s K' => ∃ i, F K' (s i) ≠ F K (s i)
    (inversionEventProbability F I ρ bad ≤
      inversionEventProbability F I ρ inconsistent +
        (Fintype.card κ : ℝ≥0∞) * (1 - (ε : ℝ≥0∞)) ^ m) ∧
    (∀ (δ : ℝ≥0) (hδ : 0 < δ),
      Real.log (Fintype.card κ) + Real.log (1 / (δ : ℝ)) ≤ (ε : ℝ) * m →
      inversionEventProbability F I ρ bad ≤
        inversionEventProbability F I ρ inconsistent + (δ : ℝ≥0∞)) ∧
    (∀ (J : LabeledSample (Fin n → Bool) Bool m → κ) (η : ℝ≥0),
      (∀ S, I S = PMF.pure (J S)) →
      (∀ K, inversionEventProbability F I (PMF.pure K) inconsistent ≤ (η : ℝ≥0∞)) →
      LearnsUniformExamples (fun S => F (J S)) (Set.range F) ε
        (η + (Fintype.card κ : ℝ≥0) * (1 - ε) ^ m))

end Cslib.LabellingMapInversionWanted
