/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- A generative oracle for a finite state space with measurable singletons satisfies two
conditions: every fixed response `oracle t s a` is measurable, and, for every finite adaptive
query strategy, each exact transcript has probability equal to the product of the queried
transition probabilities. These conditions specify fresh next-state samples with the queried
transition law. The natural-number argument counts calls; `q t` chooses the next state-action
pair from the preceding `t.val` outputs.

Source: Kakade, *On the Sample Complexity of Reinforcement Learning* (2003), Section 2.4 and
Definition 2.4.1, specialized to next-state outputs with known deterministic rewards. Kakade's
device also returns a reward. -/
def IsGenerativeModel {S A Ω : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    (M : MDP S A ℝ) (oracle : ℕ → S → A → Ω → S) (μ : Measure Ω) : Prop :=
  (∀ t s a, Measurable (oracle t s a)) ∧
    ∀ (T : ℕ) (q : (t : Fin T) → (Fin t.val → S) → S × A) (y : Fin T → S),
      μ.real {ω | ∀ t : Fin T,
        let p := q t (fun k => y ⟨k.val, Nat.lt_trans k.isLt t.isLt⟩)
        oracle t.val p.1 p.2 ω = y t} =
      ∏ t : Fin T,
        let p := q t (fun k => y ⟨k.val, Nat.lt_trans k.isLt t.isLt⟩)
        M.prob p.1 p.2 (y t)

/-- Sample complexity is the number of calls in a method's query trace.

Source: Kakade, *On the Sample Complexity of Reinforcement Learning* (2003), Section 2.4. -/
def generativeSampleComplexity {S A : Type*} (calls : List (S × A)) : ℕ :=
  calls.length

/-- **Generative model and uniform sampling.** Let `M` be a stochastic MDP with finite,
nonempty state and action sets, known deterministic rewards, and discount `0 ≤ γ < 1`.
A generative oracle returns a fresh next state with the queried transition law, as specified
by `IsGenerativeModel`, including queries chosen from previous outputs.

For `N ≥ 1`, enumerate all triples `(s, a, i)` with `i : Fin N` and make one call for each
triple. This makes exactly `N` calls at each pair and `N * |S| * |A|` calls in total.
All samples are jointly independent, and each has law `M.prob s a`. For every sample outcome,
the empirical MDP retains the rewards and discount and replaces each transition row by
`(1 / N) * ∑ i, 1{sample s a i = y}`; these rows are probability distributions.
The finite state space has measurable singletons, so its transition laws are measurable.
Measurability of the samples comes from the first conjunct of `hOracle`.
Discount is separate from the repository's `MDP`, hence the empirical model is
returned together with its unchanged discount.

Sources: Kakade, *On the Sample Complexity of Reinforcement Learning* (2003), Section 2.4,
Definition 2.4.1 (next-state specialization; the original device also returns a reward);
Azar, Munos and Kappen, *Minimax PAC bounds on the sample complexity of
reinforcement learning with a generative model* (2013), Section 2.1 and Algorithm 3,
doi:10.1007/s10994-013-5368-1; Li, Wei, Chi, Gu and Chen, *Breaking the Sample Size Barrier
in Model-Based Reinforcement Learning with a Generative Model* (NeurIPS 2020), Section 2;
Agarwal, Kakade and Yang, *Model-Based Reinforcement Learning with a Generative Model is
Minimax Optimal* (PMLR 125, 2020), Section 2. -/
theorem_wanted generativeModel_uniformSampling {S A Ω : Type*}
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    (M : MDP S A ℝ) (hM : M.Stochastic) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (oracle : ℕ → S → A → Ω → S)
    (hOracle : IsGenerativeModel M oracle μ) (N : ℕ) (hN : 1 ≤ N) :
    let e := Fintype.equivFin (S × A × Fin N)
    let X : S × A × Fin N → Ω → S := fun j => oracle (e j).val j.1 j.2.1
    let calls : List (S × A) := List.ofFn fun k =>
      let j := e.symm k
      (j.1, j.2.1)
    (∀ j, Measurable (X j)) ∧
    iIndepFun X μ ∧
    (∀ (j : S × A × Fin N) (y : S), μ.real (X j ⁻¹' {y}) = M.prob j.1 j.2.1 y) ∧
    generativeSampleComplexity calls = N * Fintype.card S * Fintype.card A ∧
    (∀ s a, (calls.filter fun p => p = (s, a)).length = N) ∧
    ∀ ω, ∃ empirical : MDP S A ℝ × ℝ,
      empirical.1.reward = M.reward ∧
      empirical.2 = γ ∧
      (∀ s a y, empirical.1.prob s a y =
        (1 / (N : ℝ)) * ∑ i : Fin N, if X (s, a, i) ω = y then (1 : ℝ) else 0) ∧
      empirical.1.Stochastic

end Cslib.Algorithms.Lean.MarkovDecision
