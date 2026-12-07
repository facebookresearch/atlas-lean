/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Probability.SecretaryWithAdvice

/-- Arrival-order ranks (larger is better) paired with the advice at each arrival. -/
abbrev Arrival (n : ℕ) (S : Type*) := Equiv.Perm (Fin n) × (Fin n → S)

instance ranksMeasurableSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) :=
  MeasurableSpace.comap (fun σ : Equiv.Perm (Fin n) => fun i => σ i) inferInstance

/-- The observed signals and all pairwise rank comparisons through arrival `i`. -/
def history {n : ℕ} {S : Type*} (i : Fin n) (x : Arrival n S) :
    (Fin (i.val + 1) → S) × (Fin (i.val + 1) → Fin (i.val + 1) → Bool) :=
  (fun j => x.2 (j.castLE (Nat.succ_le_of_lt i.isLt)),
   fun j k => decide (x.1 (j.castLE (Nat.succ_le_of_lt i.isLt)) <
     x.1 (k.castLE (Nat.succ_le_of_lt i.isLt))))

/-- A policy returns its sole hire time, or `none` if it rejects every candidate. At time `i`,
its acceptance event uses only the observed history and its internal random seed. -/
def Admissible {n : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
    (τ : Arrival n S × R → Option (Fin n)) : Prop :=
  ∀ i : Fin n,
    MeasurableSet[MeasurableSpace.comap (fun z : Arrival n S × R => (history i z.1, z.2))
      inferInstance] {z | τ z = some i}

/-- The product measure of the event that the sole hire is best among all candidates, with an
independent seed; for probability laws and an admissible policy, this is the win probability. -/
noncomputable def winProbability {n : ℕ} {S R : Type*}
    [MeasurableSpace S] [MeasurableSpace R]
    (μ : Measure (Arrival n S)) (ν : Measure R)
    (τ : Arrival n S × R → Option (Fin n)) : ℝ≥0∞ :=
  (μ.prod ν) {z | ∃ i : Fin n, τ z = some i ∧ ∀ j : Fin n, z.1.1 j ≤ z.1.1 i}

/-- **Secretary problem with advice.** For `n > 0`, the known probability law `μ` jointly
specifies the arrival-order permutation of distinct ranks and the advice signals. The signal
space is any measurable space, allowing real-valued full-information advice; neither independence
of ranks and advice nor uniform arrivals is required. Larger ranks are better.

An admissible policy observes only the signals and relative order through the current arrival.
It rejects until its chosen time, irrevocably hires the current candidate at that time and ends
the game; `none` rejects everyone. Its win event is exactly hiring the globally best candidate,
so hiring nobody loses. The objective value is the least upper bound of the win probabilities
over all admissible policies; no attainment or numerical guarantee is asserted.

`ν` is the law of an internal seed independent of the input. The binders allow any random seed
space and probability law, including a one-point space for deterministic policies. Measurability
of the signals and acceptance events makes these probabilities well-defined, without imposing
finiteness or countability on the advice space.

Source: Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii,
*Secretaries with Advice*, EC (2021); Mathematics of Operations Research 49(2) (2024),
arXiv:2011.06726, Sections 1–2. -/
noncomputable def secretaryWithAdvice {n : ℕ} (_hn : 0 < n) {S R : Type*}
    [MeasurableSpace S] [MeasurableSpace R]
    (μ : Measure (Arrival n S)) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν] :
    {v : ℝ≥0∞ // IsLUB
      (Set.range (fun τ : {τ : Arrival n S × R → Option (Fin n) // Admissible τ} =>
        winProbability μ ν τ.1)) v} :=
  ⟨sSup _, isLUB_sSup _⟩

end MathlibExt.Probability.SecretaryWithAdvice
