/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Composition.Prod
public import MathlibExt.LinearAlgebra.Matrix.BoundedFactorizationRank

/-!
# Witness rank

A measurable finite-horizon contextual decision process and its bounded-factorization witness rank.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.WitnessRank

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-- A model has its own initial law and measurable reward and transition probability kernels. -/
structure Model (X A : Type*) [MeasurableSpace X] [MeasurableSpace A] where
  init : Measure X
  init_probability : IsProbabilityMeasure init
  reward : Kernel (X × A) ℝ
  reward_markov : IsMarkovKernel reward
  transition : Kernel (X × A) X
  transition_markov : IsMarkovKernel transition

attribute [instance] Model.init_probability Model.reward_markov Model.transition_markov

/-- The independent reward and next-context law conditional on a context and action. -/
noncomputable def stepLaw {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (M : Model X A) (x : X) (a : A) : Measure (ℝ × X) :=
  (M.reward.prod M.transition) (x, a)

/-- The `bind`/`map` measure recursion for context and accumulated reward after `n` steps
of `π`; the rollout probability law when `π` is measurable. -/
noncomputable def accumulatedRewardLaw {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] (M : Model X A) (π : X → A) : ℕ → Measure (X × ℝ)
  | 0 => M.init.map fun x => (x, (0 : ℝ))
  | n + 1 => (accumulatedRewardLaw M π n).bind fun p =>
      (stepLaw M p.1 (π p.1)).map fun z => (z.2, p.2 + z.1)

/-- Levels `0, …, H` represent source levels `1, …, H + 1`, with level `H` terminal.
Levels are measurable, initial mass sits on level zero, transitions from levels below `H`
land on the next level, rewards lie in `[0, 1]` almost surely, and total reward through `H`
is at most one almost surely under every measurable deterministic policy. -/
def IsContextualDecisionProcess {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    {H : ℕ} (level : X → Fin (H + 1)) (M : Model X A) : Prop :=
  Measurable (fun x => (level x).val) ∧
  (∀ᵐ x ∂M.init, (level x).val = 0) ∧
  (∀ x a, (level x).val < H →
    ∀ᵐ x' ∂M.transition (x, a), (level x').val = (level x).val + 1) ∧
  (∀ x a, ∀ᵐ r ∂M.reward (x, a), r ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ π : X → A, Measurable π → ∀ᵐ z ∂accumulatedRewardLaw M π H, z.2 ≤ 1)

/-- Finite-horizon dynamic programming within a model, with zero terminal value. -/
noncomputable def optimalValueSteps {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] (M : Model X A) : ℕ → X → ℝ
  | 0, _ => 0
  | n + 1, x => Finset.univ.sup' Finset.univ_nonempty fun a =>
      (∫ r, r ∂M.reward (x, a)) + ∫ x', optimalValueSteps M n x' ∂M.transition (x, a)

/-- Optimal value at a context, independent of the model's initial distribution. -/
noncomputable def optimalValue {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (M : Model X A) (x : X) : ℝ :=
  optimalValueSteps M (H - (level x).val) x

/-- Optimal action value, with zero value at terminal contexts. -/
noncomputable def optimalActionValue {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (M : Model X A) (x : X) (a : A) : ℝ :=
  if (level x).val = H then 0 else
    (∫ r, r ∂M.reward (x, a)) +
      ∫ x', optimalValueSteps M (H - (level x).val - 1) x' ∂M.transition (x, a)

/-- A measurable policy selects an optimal action at every context in its own model. -/
def IsOptimalPolicy {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (M : Model X A) (π : X → A) : Prop :=
  Measurable π ∧ ∀ x, optimalActionValue level M x (π x) = optimalValue level M x

/-- The `bind` measure recursion for context visitation in `Mstar` under `π`; the visitation
probability law when `π` is measurable. Visitation is always generated in the true
environment. -/
noncomputable def contextLaw {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (Mstar : Model X A) (π : X → A) : ℕ → Measure X
  | 0 => Mstar.init
  | n + 1 => (contextLaw Mstar π n).bind fun x => Mstar.transition (x, π x)

/-- The `bind`/`map` measure expression sharing true visitation under `π` and actions under
`π'`, with conditionals `M`; the joint probability law when `π` and `π'` are measurable. -/
noncomputable def witnessedLaw {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (Mstar : Model X A) (π π' : X → A) (M : Model X A) (h : ℕ) :
    Measure (X × A × ℝ × X) :=
  (contextLaw Mstar π h).bind fun x =>
    (stepLaw M x (π' x)).map fun z => (x, π' x, z.1, z.2)

/-- The extended-real supremum over one common test `f ∈ 𝓕` of its candidate joint integral
minus its true joint integral, not of either expectation alone; an unbounded supremum is
allowed, and the empty class gives `⊥`, so this signed supremum is not an integral
probability metric for arbitrary classes. -/
noncomputable def witnessedMisfit {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (Mstar : Model X A) (π π' : X → A) (M' : Model X A) (h : ℕ)
    (𝓕 : Set (X × A × ℝ × X → ℝ)) : EReal :=
  ⨆ f ∈ 𝓕,
    ((∫ z, f z ∂witnessedLaw Mstar π π' M' h) -
      ∫ z, f z ∂witnessedLaw Mstar π π' Mstar h : ℝ)

/-- The expectation of `Q_M′(x, a) − r − Q_M′(y, π′(y))` in the true environment, rolling
in with `π` and acting with the supplied `π'`. -/
noncomputable def averageBellmanError {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (Mstar : Model X A) (π π' : X → A) (M' : Model X A) (h : ℕ) : ℝ :=
  ∫ z, optimalActionValue level M' z.1 z.2.1 - z.2.2.1 -
    optimalActionValue level M' z.2.2.2 (π' z.2.2.2)
    ∂witnessedLaw Mstar π π' Mstar h

/-- Assumption 2: a finite symmetric measurable test class, bounded by two,
dominates Bellman error. -/
def IsBellmanDominated {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (Mstar : Model X A) (pol : Model X A → X → A) (𝓜 : Finset (Model X A))
    (𝓕 : Set (X × A × ℝ × X → ℝ)) : Prop :=
  𝓕.Finite ∧
  (∀ f ∈ 𝓕, -f ∈ 𝓕) ∧
  (∀ f ∈ 𝓕, Measurable f ∧ ∀ z, |f z| ≤ 2) ∧
  ∀ (h : Fin H) (M M' : 𝓜),
    (averageBellmanError level Mstar (pol M) (pol M') M' h : EReal) ≤
      witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕

/-- Matrices between the scaled Bellman errors and the witnessed misfits, entry by entry. -/
def witnessMatrices {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (Mstar : Model X A) (pol : Model X A → X → A) (𝓜 : Finset (Model X A))
    (𝓕 : Set (X × A × ℝ × X → ℝ)) (κ : ℝ) (h : Fin H) : Set (Matrix 𝓜 𝓜 ℝ) :=
  {B | ∀ M M' : 𝓜,
    κ * averageBellmanError level Mstar (pol M) (pol M') M' h ≤ B M M' ∧
      (B M M' : EReal) ≤ witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕}

/-- Stagewise witness rank: the extended-natural infimum of the `β`-bounded factorization
ranks over the admissible matrices (bounded, not ordinary, ranks: `[2]` has ordinary rank
`1` but bounded factorization rank `∞` at `β = 1`). -/
noncomputable def witnessRank {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (Mstar : Model X A) (pol : Model X A → X → A) (𝓜 : Finset (Model X A))
    (𝓕 : Set (X × A × ℝ × X → ℝ)) (κ β : ℝ) (h : Fin H) : ℕ∞ :=
  ⨅ B ∈ witnessMatrices level Mstar pol 𝓜 𝓕 κ h, B.boundedFactorizationRank β

/-- Supremum of the stagewise witness rank over the finite horizon (zero for an empty
horizon). -/
noncomputable def maxWitnessRank {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (level : X → Fin (H + 1))
    (Mstar : Model X A) (pol : Model X A → X → A) (𝓜 : Finset (Model X A))
    (𝓕 : Set (X × A × ℝ × X → ℝ)) (κ β : ℝ) : ℕ∞ :=
  ⨆ h : Fin H, witnessRank level Mstar pol 𝓜 𝓕 κ β h

/-- **Witness rank.** For a finite model class on a general measurable context space, the
stagewise rank is the least nonnegative `β`-bounded-factorization dimension of a matrix
between scaled average Bellman errors and witnessed model misfits. Dimension zero is
allowed, and the rank is infinite exactly when no admissible bounded factorization exists.
These characterizations hold for an arbitrary test class, assuming `H > 0`, `0 < κ ≤ 1`
and `β > 0`; the horizon supremum is attained at some stage. Bellman domination is needed
only for the conditional claim that the real-projected misfit matrix is admissible and that
some admissible matrix attains the minimum, including an infinite minimum.

Models share the measurable context and finite nonempty action spaces and the level partition;
their initial distributions may differ. Reward and transition kernels are measurable probability
kernels, rewards lie in `[0, 1]`, and total reward is at most one almost surely under every
measurable deterministic policy. Selected policies are measurable and optimal at every context
in their own models. Optimal values are computed by finite-horizon dynamic programming,
independently of initial laws. Misfit chooses one test before averaging, uses true visitation,
and draws rewards and next contexts independently. Extended-real misfits retain an unbounded
supremum for arbitrary test classes (the empty class gives `⊥`, so not an integral probability
metric in general). Lean stage `h` is source stage `h + 1`, and terminal action values vanish
at level `H`.

This states the source's Definition 5 in extended-natural form: the rank is the `ℕ∞` infimum
of `Matrix.boundedFactorizationRank` over the admissible matrices, and the attainment claim
says the infimum is a minimum.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford,
*Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements
 over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933;
https://arxiv.org/abs/1811.08540v3, Sections 2.1–2.2, Definition 3, Eqs. (2)–(4),
Assumption 2 and Definition 5. -/
theorem_wanted witnessRank_characterization {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {H : ℕ} (hH : 0 < H) (level : X → Fin (H + 1))
    (Mstar : Model X A) (pol : Model X A → X → A)
    (𝓜 : Finset (Model X A)) (𝓕 : Set (X × A × ℝ × X → ℝ)) (κ β : ℝ)
    (hcdpStar : IsContextualDecisionProcess level Mstar)
    (hcdp : ∀ M ∈ 𝓜, IsContextualDecisionProcess level M)
    (hpol : ∀ M ∈ 𝓜, IsOptimalPolicy level M (pol M))
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 0 < β) :
    (∀ h : Fin H,
      (∀ k : ℕ, witnessRank level Mstar pol 𝓜 𝓕 κ β h ≤ (k : ℕ∞) ↔
        ∃ U V : Matrix 𝓜 (Fin k) ℝ,
          U * Vᵀ ∈ witnessMatrices level Mstar pol 𝓜 𝓕 κ h ∧
            ∀ M M' : 𝓜, ‖WithLp.toLp 2 (U M)‖ * ‖WithLp.toLp 2 (V M')‖ ≤ β) ∧
      (witnessRank level Mstar pol 𝓜 𝓕 κ β h = ⊤ ↔
        ¬ ∃ (k : ℕ) (U V : Matrix 𝓜 (Fin k) ℝ),
          U * Vᵀ ∈ witnessMatrices level Mstar pol 𝓜 𝓕 κ h ∧
            ∀ M M' : 𝓜, ‖WithLp.toLp 2 (U M)‖ * ‖WithLp.toLp 2 (V M')‖ ≤ β) ∧
      (IsBellmanDominated level Mstar pol 𝓜 𝓕 →
        (fun M M' : 𝓜 => (witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕).toReal) ∈
          witnessMatrices level Mstar pol 𝓜 𝓕 κ h ∧
        ∃ B ∈ witnessMatrices level Mstar pol 𝓜 𝓕 κ h,
          B.boundedFactorizationRank β = witnessRank level Mstar pol 𝓜 𝓕 κ β h)) ∧
    maxWitnessRank level Mstar pol 𝓜 𝓕 κ β =
      ⨆ h : Fin H, witnessRank level Mstar pol 𝓜 𝓕 κ β h ∧
    ∃ h : Fin H,
      maxWitnessRank level Mstar pol 𝓜 𝓕 κ β = witnessRank level Mstar pol 𝓜 𝓕 κ β h

end Cslib.Algorithms.Lean.MarkovDecision.WitnessRank

end
