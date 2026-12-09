/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.PartialSups
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.HittingTime

/-!
# Finite path counting for the fair simple random walk

`ProbabilityTheory.SimpleRandomWalkMaximum.walkPosition` is the position after finitely many
increments. `ProbabilityTheory.SimpleRandomWalkMaximum.admissiblePaths` describes lattice paths
starting at zero with steps of size `±1`, and
`ProbabilityTheory.SimpleRandomWalkMaximum.positionPath` records all positions through a given time.

## Main results

* `ProbabilityTheory.SimpleRandomWalkMaximum.step_pattern_probability`: each admissible increment
  pattern has probability `2⁻ⁿ` for independent measurable fair `±1` increments.
* `ProbabilityTheory.SimpleRandomWalkMaximum.finite_path_counting`: for independent measurable
  increments taking values `±1` almost surely, each sign with probability `1/2`, the probability
  of an arbitrary set of position paths is its number of admissible paths divided by `2ⁿ`.

## References

Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
[The Simple Random Walk](https://www.randomservices.org/random/bernoulli/Walk.html),
section *The Maximum Position*;
William Feller, *An Introduction to Probability Theory and Its Applications*, vol. I,
third edition, Wiley, 1968, chapter III (Fluctuations in Coin Tossing and Random Walks).
-/

@[expose] public section

namespace ProbabilityTheory.SimpleRandomWalkMaximum

open MeasureTheory

/-- Position after `n` steps, with `X 0` denoting the source's first increment `ξ₁`.
The empty sum gives `S₀ = 0`. -/
def walkPosition {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  ∑ i ∈ Finset.range n, X i ω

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

private theorem path_ext (n : ℕ) (p q : Fin (n + 1) → ℤ) (h0 : p 0 = q 0)
    (hstep : ∀ i : Fin n, p i.succ - p i.castSucc = q i.succ - q i.castSucc) : p = q := by
  funext k
  induction k using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    have hi := hstep i
    omega

private theorem admissiblePaths_finite (n : ℕ) : (admissiblePaths n).Finite := by
  classical
  let f : admissiblePaths n → (Fin n → Bool) :=
    fun p i => decide (p.1 i.succ - p.1 i.castSucc = 1)
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply path_ext n p.1 q.1 (p.2.1.trans q.2.1.symm)
    intro i
    have hi := congrFun h i
    rcases p.2.2 i with hp | hp <;> rcases q.2.2 i with hq | hq <;> simp_all [f]
  have := Finite.of_injective f hf
  exact Set.toFinite _

private theorem positionPath_step {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω)
    (i : Fin n) : positionPath X n ω i.succ - positionPath X n ω i.castSucc = X i ω := by
  simp [positionPath, walkPosition, Finset.sum_range_succ]

private theorem path_fiber {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ)
    (p : Fin (n + 1) → ℤ) (hp : p 0 = 0) :
    {ω | positionPath X n ω = p} =
      ⋂ i : Fin n, {ω | X i ω = p i.succ - p i.castSucc} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · intro h i
    rw [← h, positionPath_step]
  · intro h
    apply path_ext n (positionPath X n ω) p
    · simpa [positionPath, walkPosition] using hp.symm
    · intro i
      rw [positionPath_step, h i]

private theorem path_fiber_measure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ) (hMeas : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ)
    (hFair : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2)
    (n : ℕ) (p : Fin (n + 1) → ℤ) (hp : p ∈ admissiblePaths n) :
    μ {ω | positionPath X n ω = p} = (1 / 2 : ENNReal) ^ n := by
  rw [path_fiber X n p hp.1]
  simpa only [Set.ofPred_forall] using
    step_pattern_probability μ X hMeas hIndep hFair n
      (fun i => p i.succ - p i.castSucc) hp.2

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
public theorem finite_path_counting {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ)
    (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hSteps : ∀ i, ∀ᵐ ω ∂μ, X i ω = 1 ∨ X i ω = -1)
    (hFair : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2)
    (n : ℕ) (A : Set (Fin (n + 1) → ℤ)) :
    μ {ω | positionPath X n ω ∈ A} =
      ((admissiblePaths n ∩ A).ncard : ENNReal) / (2 : ENNReal) ^ n
    := by
  classical
  have hfinite := (admissiblePaths_finite n).inter_of_left A
  let s := hfinite.toFinset
  have hae : ∀ᵐ ω ∂μ, positionPath X n ω ∈ admissiblePaths n := by
    filter_upwards [ae_all_iff.2 hSteps] with ω hω
    exact ⟨by simp [positionPath, walkPosition], fun i => by
      simpa only [positionPath_step] using hω i⟩
  have hevent : {ω | positionPath X n ω ∈ A} =ᵐ[μ]
      positionPath X n ⁻¹' (↑s : Set (Fin (n + 1) → ℤ)) := by
    filter_upwards [hae] with ω hω
    simp [s, hω]
  have hmeas : Measurable (positionPath X n) := by
    apply Measurable.of_eval
    intro k
    simpa only [positionPath, walkPosition] using
      Finset.measurable_sum (Finset.range k.val) (fun i _ => hMeas i)
  rw [measure_congr hevent, ← sum_measure_preimage_singleton s
    (fun p _ => hmeas (measurableSet_singleton p))]
  have hf (p : Fin (n + 1) → ℤ) (hp : p ∈ s) :
      μ (positionPath X n ⁻¹' {p}) = (1 / 2 : ENNReal) ^ n :=
    path_fiber_measure μ X hMeas hIndep hFair n p ((hfinite.mem_toFinset.1 hp).1)
  rw [Finset.sum_congr rfl hf]
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfinite]
  simp [div_eq_mul_inv, ENNReal.inv_pow]

end ProbabilityTheory.SimpleRandomWalkMaximum
