/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Contextual

open MeasureTheory ProbabilityTheory
open Simplex
open scoped NNReal ENNReal

/-- The completed observation/action/reward triples and the current observation. -/
abbrev History (X A : Type*) (n : ℕ) := (Fin n → X × A × ℝ) × X

/-- A measurable policy may use all completed triples, including realized rewards. -/
structure HistoryPolicy (H : ℕ) (X A : Type*) [MeasurableSpace X] [MeasurableSpace A] where
  policy : (h : Fin H) → StochasticPolicy (History X A h.val) A
  measurable_prob : ∀ h a, Measurable (fun s => (policy h).prob s a)

/-- Joint reward/next-observation kernels; no Markov assumption on observations is imposed. -/
structure Dynamics (H : ℕ) (X A : Type*) [MeasurableSpace X] [MeasurableSpace A] where
  initial : ProbabilityMeasure X
  step : (h : Fin H) → Kernel (History X A h.val × A) (ℝ × X)
  markov : ∀ h, IsMarkovKernel (step h)

/-- Append the realized triple, retaining the next observation separately. -/
def appendHistory {X A : Type*} {n : ℕ} (s : History X A n) (a : A) (rx : ℝ × X) :
    History X A (n + 1) :=
  (Fin.snoc s.1 (s.2, a, rx.1), rx.2)

/-- The law after `n` actions, obtained by sampling the policy and the joint transition kernel. -/
noncomputable def historyLaw {H : ℕ} {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] (D : Dynamics H X A) (π : HistoryPolicy H X A) :
    (n : ℕ) → n ≤ H → Measure (History X A n)
  | 0, _ => (D.initial : Measure X).map (fun x => (Fin.elim0, x))
  | n + 1, hn =>
      (historyLaw D π n (Nat.le_of_succ_le hn)).bind fun s =>
        ∑ a : A, ENNReal.ofReal ((π.policy ⟨n, Nat.lt_of_succ_le hn⟩).prob s a) •
          (D.step ⟨n, Nat.lt_of_succ_le hn⟩ (s, a)).map (appendHistory s a)

/-- An episodic process with almost-sure reward normalization under every measurable policy. -/
structure ContextualDecisionProcess (H : ℕ) (X A : Type*) [MeasurableSpace X]
    [MeasurableSpace A] [Fintype A] extends Dynamics H X A where
  horizon_pos : 0 < H
  rewards_nonneg : ∀ π : HistoryPolicy H X A,
    ∀ᵐ s ∂historyLaw toDynamics π H le_rfl, ∀ i : Fin H, 0 ≤ (s.1 i).2.2
  rewards_total_le_one : ∀ π : HistoryPolicy H X A,
    ∀ᵐ s ∂historyLaw toDynamics π H le_rfl, ∑ i : Fin H, (s.1 i).2.2 ≤ 1

/-- Level-wise bounded action values with a measurable choice of greedy action. -/
structure ActionValueFunction (H : ℕ) (X A : Type*) [MeasurableSpace X]
    [MeasurableSpace A] where
  value : Fin H → X → A → ℝ
  measurable_value : ∀ h a, Measurable (fun x => value h x a)
  value_mem : ∀ h x a, value h x a ∈ Set.Icc 0 1
  greedy : Fin H → X → A
  measurable_greedy : ∀ h, Measurable (greedy h)
  is_greedy : ∀ h x a, value h x a ≤ value h x (greedy h x)

/-- The greedy continuation, with zero at and beyond the terminal boundary. -/
noncomputable def continuation {H : ℕ} {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (f : ActionValueFunction H X A) (n : ℕ) (x : X) : ℝ :=
  if hn : n < H then f.value ⟨n, hn⟩ x (f.greedy ⟨n, hn⟩ x) else 0

/-- Embed a measurable deterministic reactive policy using the prerequisite stochastic policy. -/
noncomputable def reactivePolicy {H : ℕ} {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
    (π : Fin H → X → A) (hπ : ∀ h, Measurable (π h)) : HistoryPolicy H X A where
  policy h := StochasticPolicy.ofDet (fun s => π h s.2)
  measurable_prob h a := by
    classical
    simp only [StochasticPolicy.ofDet_prob]
    exact Measurable.ite
      (measurableSet_eq_fun measurable_const ((hπ h).comp measurable_snd))
      measurable_const measurable_const

/-- Roll in with `f'` strictly before `h`, then test the greedy policy of `f`. -/
noncomputable def hybridPolicy {H : ℕ} {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
    (f' f : ActionValueFunction H X A) (h : Fin H) : HistoryPolicy H X A :=
  reactivePolicy (fun j => if j.val < h.val then f'.greedy j else f.greedy j)
    (fun j => by
      split_ifs
      · exact f'.measurable_greedy j
      · exact f.measurable_greedy j)

/-- The tested transition law; later actions cannot affect this truncated trajectory. -/
noncomputable def testedLaw {H : ℕ} {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
    (D : ContextualDecisionProcess H X A) (f' f : ActionValueFunction H X A) (h : Fin H) :
    Measure (History X A (h.val + 1)) :=
  historyLaw D.toDynamics (hybridPolicy f' f h) (h.val + 1) (Nat.succ_le_of_lt h.isLt)

/-- A common dimension for every level, with the Euclidean norm-product bound. -/
def BellmanFactorizes {H : ℕ} {I : Type*} (E : Fin H → I → I → ℝ) (ζ : ℝ≥0) (M : ℕ) :
    Prop :=
  ∃ ν ξ : Fin H → I → EuclideanSpace ℝ (Fin M),
    ∀ h f' f, E h f' f = inner ℝ (ν h f') (ξ h f) ∧ ‖ν h f'‖ * ‖ξ h f‖ ≤ (ζ : ℝ)

/-- **Contextual decision processes and Bellman rank.** Construct the average Bellman errors
and their least common factorization dimension at the fixed finite norm bound `ζ`.
Observations are arbitrary measurable objects; actions have the discrete measurable structure.
The process kernels condition on full histories, and realized rewards are nonnegative with
episode total at most one almost surely under every measurable history policy. Value functions
take values in `[0,1]` and carry measurable greedy policies. The trajectory uses the roll-in
policy before the tested level and the tested policy at that level. At the last level its
continuation is zero. The extended-natural rank is infinite precisely when no finite dimension
works at this fixed norm bound; otherwise it is the least dimension of the Euclidean
factorizations, uniformly over all levels and pairs of functions in `F`.

Source: N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford, R. E. Schapire,
*Contextual Decision Processes with Low Bellman Rank are PAC-Learnable*, ICML 2017,
arXiv:1610.09512, Definitions 1, 2 and 5 and Assumption 1. Levels here start at zero. -/
def_wanted bellmanRank {H : ℕ} {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    (D : ContextualDecisionProcess H X A) (F : Set (ActionValueFunction H X A)) (ζ : ℝ≥0) :
    { data : (Fin H → F → F → ℝ) × ℕ∞ //
      (∀ (h : Fin H) (f' f : F), data.1 h f' f =
        ∫ s, let t := s.1 (Fin.last h.val)
          f.val.value h t.1 (f.val.greedy h t.1) - t.2.2 -
            continuation f.val (h.val + 1) s.2 ∂testedLaw D f'.val f.val h) ∧
      (∀ (f : F) (x : X), continuation f.val H x = 0) ∧
      (∀ (h : Fin H) (hh : h.val + 1 = H) (f' f : F), data.1 h f' f =
        ∫ s, let t := s.1 (Fin.last h.val)
          f.val.value h t.1 (f.val.greedy h t.1) - t.2.2 ∂testedLaw D f'.val f.val h) ∧
      (∀ M : ℕ, data.2 = (M : ℕ∞) ↔
        IsLeast {m : ℕ | BellmanFactorizes data.1 ζ m} M) ∧
      (data.2 = ⊤ ↔ ¬ ∃ M : ℕ, BellmanFactorizes data.1 ζ M) }

end Cslib.Algorithms.Lean.MarkovDecision.Contextual
