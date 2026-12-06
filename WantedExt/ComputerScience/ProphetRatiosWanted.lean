/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Stopping

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory.ProphetRatios

abbrev Rewards (n : ℕ) := Fin (n + 1) → ℝ

abbrev ArrivalSample (n : ℕ) := (Fin (n + 1) → Fin (n + 1)) × Rewards n

abbrev ArrivalOrder (n : ℕ) := Equiv.Perm (Fin (n + 1))

inductive ArrivalModel
  | adversarialOrder
  | iid
  | randomOrder
  | orderSelection
  deriving DecidableEq

noncomputable def maximumReward {n : ℕ} (x : Rewards n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

noncomputable def prophetExpectation {n : ℕ} (μ : Measure (Rewards n)) : ℝ :=
  ∫ x, maximumReward x ∂μ

/-- A prophet instance: `μ` is a probability law on reward vectors whose coordinates are
independent and almost surely nonnegative, whose maximum is integrable, and whose expected
maximum is strictly positive. -/
def IsProphetInstance {n : ℕ} (μ : Measure (Rewards n)) : Prop :=
  IsProbabilityMeasure μ ∧
  iIndepFun (fun i (x : Rewards n) => x i) μ ∧
  (∀ᵐ x ∂μ, ∀ i, 0 ≤ x i) ∧
  Integrable maximumReward μ ∧
  0 < prophetExpectation μ

def HasIdenticalMarginals {n : ℕ} (μ : Measure (Rewards n)) : Prop :=
  ∀ i j, IdentDistrib (fun x : Rewards n => x i) (fun x : Rewards n => x j) μ μ

def knownOrderFiltration {n : ℕ} (π : ArrivalOrder n) :
    Filtration (Fin (n + 1)) (inferInstance : MeasurableSpace (Rewards n)) :=
  Filtration.natural (fun t (x : Rewards n) => x (π t))
    (fun t => (measurable_pi_apply (π t)).stronglyMeasurable)

def arrivalObservation {n : ℕ} (t : Fin (n + 1)) (ω : ArrivalSample n) :
    Fin (n + 1) × ℝ :=
  (ω.1 t, ω.2 (ω.1 t))

def randomOrderFiltration (n : ℕ) :
    Filtration (Fin (n + 1)) (inferInstance : MeasurableSpace (ArrivalSample n)) :=
  Filtration.natural arrivalObservation (fun t => by
    classical
    apply Measurable.stronglyMeasurable
    apply Measurable.prodMk
    · exact (measurable_pi_apply t).comp measurable_fst
    · have h : (fun ω : ArrivalSample n => ω.2 (ω.1 t)) =
          fun ω => ∑ i, if ω.1 t = i then ω.2 i else 0 := by
        funext ω
        simp
      rw [h]
      apply Finset.measurable_sum
      intro i _
      exact Measurable.ite
        (measurableSet_eq_fun ((measurable_pi_apply t).comp measurable_fst) measurable_const)
        ((measurable_pi_apply i).comp measurable_snd) measurable_const)

/-- The reward of a stopping decision for the arrival order `π`: stopping at position `t` pays
`x (π t)`, the reward of the item arriving there, and no acceptance, represented by `⊤`, pays
zero. -/
noncomputable def stoppingReward {n : ℕ} (π : ArrivalOrder n)
    (τ : WithTop (Fin (n + 1))) (x : Rewards n) : ℝ :=
  match τ with
  | ⊤ => 0
  | (t : Fin (n + 1)) => x (π t)

def IsKnownOrderRule {n : ℕ} (μ : Measure (Rewards n)) (π : ArrivalOrder n)
    (τ : Rewards n → WithTop (Fin (n + 1))) : Prop :=
  IsStoppingTime (knownOrderFiltration π) τ ∧
  Integrable (fun x => stoppingReward π (τ x) x) μ

def IsRandomOrderRule {n : ℕ} (μ : Measure (Rewards n))
    (τ : ArrivalSample n → WithTop (Fin (n + 1))) : Prop :=
  IsStoppingTime (randomOrderFiltration n) τ ∧
  ∀ π : ArrivalOrder n, Integrable (fun x => stoppingReward π (τ (π, x)) x) μ

/-- The expected reward of a random-order rule `τ`: for each arrival order `π`, integrate the
reward `stoppingReward π (τ (π, x)) x` against the reward law `μ`, then take the arithmetic mean
of these integrals over all `(n + 1)!` orders, each with weight `1 / (n + 1)!`. -/
noncomputable def randomOrderExpectation {n : ℕ} (μ : Measure (Rewards n))
    (τ : ArrivalSample n → WithTop (Fin (n + 1))) : ℝ :=
  (∑ π : ArrivalOrder n, ∫ x, stoppingReward π (τ (π, x)) x ∂μ) /
    Fintype.card (ArrivalOrder n)

noncomputable def achievableRewards {n : ℕ} (model : ArrivalModel)
    (μ : Measure (Rewards n)) : Set ℝ :=
  match model with
  | .randomOrder =>
    {r | ∃ τ, IsRandomOrderRule μ τ ∧ r = randomOrderExpectation μ τ}
  | .orderSelection =>
    {r | ∃ π τ, IsKnownOrderRule μ π τ ∧ r = ∫ x, stoppingReward π (τ x) x ∂μ}
  | .adversarialOrder | .iid =>
    {r | ∃ τ, IsKnownOrderRule μ (Equiv.refl _) τ ∧
      r = ∫ x, stoppingReward (Equiv.refl _) (τ x) x ∂μ}

/-- First threshold crossing, including equality; no crossing gives `⊤`. -/
noncomputable def firstThresholdTime {n : ℕ}
    (b : (Fin (n + 1) → Fin (n + 1)) → Fin (n + 1) → ℝ)
    (ω : ArrivalSample n) : WithTop (Fin (n + 1)) := by
  classical
  let accepted := Finset.univ.filter (fun t => b ω.1 t ≤ ω.2 (ω.1 t))
  exact if h : accepted.Nonempty then (accepted.min' h : WithTop (Fin (n + 1))) else ⊤

def IsNonadaptive {n : ℕ} (τ : ArrivalSample n → WithTop (Fin (n + 1))) : Prop :=
  ∃ θ : Fin (n + 1) → ℝ, τ = firstThresholdTime (fun π t => θ (π t))

noncomputable def previouslyArrived {n : ℕ}
    (π : Fin (n + 1) → Fin (n + 1)) (t : Fin (n + 1)) : Finset (Fin (n + 1)) := by
  classical
  exact (Finset.univ.filter (fun s => s < t)).image π

def IsAdaptive {n : ℕ} (τ : ArrivalSample n → WithTop (Fin (n + 1))) : Prop :=
  ∃ θ : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ,
    τ = firstThresholdTime (fun π t => θ (previouslyArrived π t) (π t))

def IsTimeIndexed {n : ℕ} (τ : ArrivalSample n → WithTop (Fin (n + 1))) : Prop :=
  ∃ θ : Fin (n + 1) → ℝ, τ = firstThresholdTime (fun _ t => θ t)

/-- **Gambler-to-prophet ratios under different arrival models.** For each model, take the
infimum over finite independent nonnegative reward instances with strictly positive, finite
expected maximum, of the supremum of expected stopping reward divided by expected maximum.
The joint law is known before choosing a rule. Coordinate variables are Borel measurable;
`Integrable maximumReward` expresses finiteness of the expectation. The size is `n + 1`,
excluding empty families. Stopping times allow irrevocable acceptance of at most one item,
with zero reward on no acceptance. Integrability of the stopping reward is stated explicitly.

Adversarial order is fixed and known; relabeling items makes it the identity order without
changing the infimum over instances. The i.i.d. model restricts to identical coordinate laws.
Random order (prophet secretary) averages uniformly over all permutations, with only arrived
identities and values revealed. In order selection, the supremum also chooses a permutation
before any reward is observed. Rules may depend on the instance's known law.

`IsNonadaptive` fixes item-indexed thresholds before observations. `IsAdaptive` lets the
arriving item's threshold depend on the set of previously arrived items. `IsTimeIndexed`
fixes thresholds by arrival position, irrespective of item identity. All accept the first
value meeting its threshold, including ties. These classify threshold rules; the ratio's
supremum ranges over all admissible stopping rules.

Sources: J. Correa, P. Foncea, R. Hoeksma, T. Oosterwijk and T. Vredeveld,
*Posted Price Mechanisms and Optimal Threshold Strategies for Random Arrivals*,
Mathematics of Operations Research 46(4) (2021), Sections 1.2, 3 and 4;
H. Esfandiari, M. Hajiaghayi, V. Liaghat and M. Monemizadeh, *Prophet Secretary*,
SIAM Journal on Discrete Mathematics 31(3) (2017);
B. Peng and Z. G. Tang, *Order Selection Prophet Inequality: From Threshold Optimization to
Arrival Time Design*, FOCS (2022), arXiv:2204.01425. -/
def_wanted prophetRatios :
    {ρ : ArrivalModel → ℝ // ∀ model, ρ model =
      sInf {v : ℝ | ∃ (n : ℕ) (μ : Measure (Rewards n)),
        IsProphetInstance μ ∧ (model = .iid → HasIdenticalMarginals μ) ∧
        v = sSup ((fun r => r / prophetExpectation μ) '' achievableRewards model μ)}}

end ProbabilityTheory.ProphetRatios

end
