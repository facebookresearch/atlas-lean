/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.PartialSups
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.HittingTime

@[expose] public section

namespace ProbabilityTheory.SimpleRandomWalkMaximum

open MeasureTheory

/-- Position after `n` steps, with `X 0` denoting the source's first increment `ξ₁`.
The empty sum gives `S₀ = 0`. -/
def walkPosition {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  ∑ i ∈ Finset.range n, X i ω

/-- The running maximum `Mₙ = max_{0 ≤ k ≤ n} Sₖ`, including time zero. -/
def runningMaximum {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  partialSups (fun k => walkPosition X k ω) n

/-- First passage to a positive integer level, with value `⊤` if the level is never reached. -/
noncomputable def firstPassageTime {Ω : Type*} (X : ℕ → Ω → ℤ)
    (a : {z : ℤ // 0 < z}) : Ω → WithTop ℕ :=
  hittingAfter (walkPosition X) {a.1} 0

/-- The lattice paths of length `n` starting at zero and taking steps of size `±1`. -/
def admissiblePaths (n : ℕ) : Set (Fin (n + 1) → ℤ) :=
  {p | p 0 = 0 ∧ ∀ i : Fin n,
    p i.succ - p i.castSucc = 1 ∨ p i.succ - p i.castSucc = -1}

/-- The position path up to and including time `n`. -/
def positionPath {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : Fin (n + 1) → ℤ :=
  fun k => walkPosition X k ω

/-- For independent fair ±1-valued random variables on a probability space, every admissible
length-`n` increment pattern has probability `2⁻ⁿ`. -/
lemma step_pattern_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ)
    (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hFair : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2)
    (n : ℕ) (ε : Fin n → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    μ {ω | ∀ i : Fin n, X i ω = ε i} = (1 / 2 : ENNReal) ^ n := by
  have hJoint := iIndepFun.map_fun_eq_pi_map
    (fun i : Fin n => (hMeas i).aemeasurable) (hIndep.precomp Fin.val_injective)
  have hEval : Measurable (fun (ω : Ω) (i : Fin n) => X i ω) := Measurable.of_eval fun i => hMeas i
  have hSet : {ω | ∀ i : Fin n, X i ω = ε i} =
      (fun (ω : Ω) (i : Fin n) => X i ω) ⁻¹' {ε} := by ext ω; simp [funext_iff]
  rw [hSet, ← Measure.map_apply hEval (measurableSet_singleton ε), hJoint,
    Measure.pi_singleton]
  have hMarginal (i : Fin n) : μ.map (X i) {ε i} = 1 / 2 := by
    rw [Measure.map_apply (hMeas i) (measurableSet_singleton _)]
    rcases hε i with h | h <;> simp only [h, Set.preimage_singleton]
    · exact (hFair i).1
    · exact (hFair i).2
  simp [hMarginal]

/-- The fair simple random walk starts at zero and has independent measurable increments,
each taking values `±1` almost surely with probability `1/2` for either sign.
Its running maximum and first passage time are `runningMaximum` and `firstPassageTime`.
Every event determined by the positions through time `n` has probability equal to the
number of its admissible paths divided by `2ⁿ`; in particular each individual admissible
path has probability `2⁻ⁿ`. This includes the unique empty path when `n = 0`.

Measurability is stated explicitly, and increments are indexed from zero rather than one.
Null exceptional outcomes are permitted by `hSteps`.

Sources: Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
[The Simple Random Walk](https://www.randomservices.org/random/bernoulli/Walk.html),
section *The Maximum Position*;
William Feller, *An Introduction to Probability Theory and Its Applications*, vol. I,
third edition, Wiley, 1968, chapter III (Fluctuations in Coin Tossing and Random Walks). -/
theorem_wanted finite_path_counting {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ)
    (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hSteps : ∀ i, ∀ᵐ ω ∂μ, X i ω = 1 ∨ X i ω = -1)
    (hFair : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2)
    (n : ℕ) (A : Set (Fin (n + 1) → ℤ)) :
    μ {ω | positionPath X n ω ∈ A} =
      ((admissiblePaths n ∩ A).ncard : ENNReal) / (2 : ENNReal) ^ n

end ProbabilityTheory.SimpleRandomWalkMaximum
