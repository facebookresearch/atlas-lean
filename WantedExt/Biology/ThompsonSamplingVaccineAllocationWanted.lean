/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Data.List.Sort

/-! # Thompson sampling for metapopulation vaccine allocation -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted

/-- Regional populations, mobility flows, epidemic rates, and vaccination costs. -/
structure Parameters (n : ℕ) where
  /-- Population, measured in people. -/
  population : Fin n → ℝ
  /-- Mobility neighbors. -/
  neighbors : Fin n → Finset (Fin n)
  /-- People moving from the first region to the second per period. -/
  flow : Fin n → Fin n → ℝ
  /-- Transmission rate per period. -/
  beta : Fin n → ℝ
  /-- Removal rate per period. -/
  gamma : Fin n → ℝ
  /-- Fraction of removals that die. -/
  mortality : Fin n → ℝ
  /-- Cost of allocating vaccination fraction one. -/
  cost : Fin n → ℝ

/-- Outflow-normalized mobility rates. -/
noncomputable def flowRate {n : ℕ} (q : Parameters n) (i j : Fin n) : ℝ :=
  q.flow i j / ∑ r, q.flow i r

/-- Total mobility divided by total population. -/
noncomputable def mobilityRatio {n : ℕ} (q : Parameters n) : ℝ :=
  (∑ i, ∑ j, q.flow i j) / ∑ i, q.population i

/-- Positive denominators and costs, nonnegative rates, balanced flows, and proportional outflow.
Positive inflow is needed for the finite turnover time used by this policy. -/
def Admissible {n : ℕ} (q : Parameters n) : Prop :=
  0 < n ∧
  (∀ i, 0 < q.population i ∧ 0 < q.cost i ∧ 0 < ∑ j, q.flow i j ∧
    0 < ∑ j, q.flow j i ∧ 0 ≤ q.beta i ∧ 0 ≤ q.gamma i ∧
    q.mortality i ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i j, 0 ≤ q.flow i j ∧ (j ∉ q.neighbors i → q.flow i j = 0)) ∧
  (∀ i j, flowRate q i j * q.population i = flowRate q j i * q.population j) ∧
  (∀ i, ∑ j, q.flow i j = mobilityRatio q * q.population i)

/-- Susceptible, infected, and recovered fractions; deaths are the residual fraction. -/
abbrev State (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)

/-- The residual death fraction. -/
def deaths {n : ℕ} (z : State n) (i : Fin n) : ℝ :=
  1 - z.1 i - z.2.1 i - z.2.2 i

/-- A physically admissible compartment state. -/
def ValidState {n : ℕ} (z : State n) : Prop :=
  ∀ i, 0 ≤ z.1 i ∧ 0 ≤ z.2.1 i ∧ 0 ≤ z.2.2 i ∧ 0 ≤ deaths z i

/-- Mobility exchange of any compartment fraction. -/
noncomputable def exchange {n : ℕ} (q : Parameters n) (u : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  mobilityRatio q * ∑ j ∈ q.neighbors i, flowRate q i j * (u j - u i)

/-- One discrete-time SIRD step, with recovered removals weighted by survival. -/
noncomputable def sirdStep {n : ℕ} (q : Parameters n) (z : State n) : State n :=
  (fun i => z.1 i - q.beta i * z.1 i * z.2.1 i + exchange q z.1 i,
   fun i => z.2.1 i + q.beta i * z.1 i * z.2.1 i - q.gamma i * z.2.1 i +
     exchange q z.2.1 i,
   fun i => z.2.2 i + (1 - q.mortality i) * q.gamma i * z.2.1 i +
     exchange q z.2.2 i)

/-- The local terms are an Euler step of the existing normalized SIR model, with a survival
factor on recovered removals and separate mobility exchange. This identifies derivatives,
not the continuous solution's values one period later. -/
theorem sirdStep_eq_sirEuler {n : ℕ} (q : Parameters n)
    (S I R : Fin n → ℝ → ℝ)
    (h : ∀ i, MathlibExt.Biology.Epidemiology.SIR.IsSolution
      (q.beta i) (q.gamma i) 1 (S i) (I i) (R i)) :
    sirdStep q (fun i => S i 0, fun i => I i 0, fun i => R i 0) =
      (fun i => S i 0 + deriv (S i) 0 + exchange q (fun j => S j 0) i,
       fun i => I i 0 + deriv (I i) 0 + exchange q (fun j => I j 0) i,
       fun i => R i 0 + (1 - q.mortality i) * deriv (R i) 0 +
         exchange q (fun j => R j 0) i) := by
  ext i <;> simp only [sirdStep,
    (h i).hasDerivAt_susceptible 0 le_rfl |>.deriv,
    (h i).hasDerivAt_infected 0 le_rfl |>.deriv,
    (h i).hasDerivAt_removed 0 le_rfl |>.deriv, div_one] <;> ring

/-- Vaccination affects controlled susceptibles; other agents allocate zero. -/
noncomputable def vaccinated {n : ℕ} (V : Finset (Fin n)) (S η x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  if i ∈ V then S i * (1 - η i * x i) else S i

/-- The unweighted sum of controlled susceptible fractions after vaccination and one epidemic
step, as in the source's displayed allocation objective. -/
noncomputable def susceptibleCount {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (z : State n) (η x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ V, (sirdStep q (vaccinated V z.1 η x, z.2.1, z.2.2)).1 i

/-- The coefficient of a controlled node's allocation in the unweighted susceptible-fraction sum.
The second sum includes that node's contributions to every controlled destination. -/
noncomputable def loss {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (z : State n) (η : Fin n → ℝ) (j : Fin n) : ℝ :=
  -(η j * z.1 j) *
    (1 - q.beta j * z.2.1 j -
      mobilityRatio q * (∑ r ∈ q.neighbors j, flowRate q j r) +
     mobilityRatio q * ∑ i ∈ V,
       if j ∈ q.neighbors i then flowRate q i j else 0)

/-- Continuous allocations satisfying the box and budget constraints, with zero elsewhere. -/
def Feasible {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (cap : Fin n → ℝ) (budget : ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, i ∈ V → x i ∈ Set.Icc 0 (cap i)) ∧
  (∀ i, i ∉ V → x i = 0) ∧ (∑ i ∈ V, q.cost i * x i) ≤ budget

/-- The fractional-knapsack linear objective. -/
noncomputable def objective {n : ℕ} (V : Finset (Fin n)) (l x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ V, l i * x i

/-- Controlled nodes in increasing loss-to-cost order. -/
noncomputable def ratioOrder {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (l : Fin n → ℝ) : List (Fin n) :=
  V.toList.mergeSort (fun i j => decide (l i / q.cost i ≤ l j / q.cost j))

/-- Fill successive fractional items, stopping expenditure on nonnegative losses. Clamping
keeps the function total on histories whose caps are not feasible. -/
noncomputable def fill {n : ℕ} (q : Parameters n) (l cap : Fin n → ℝ) :
    List (Fin n) → ℝ → (Fin n → ℝ)
  | [], _ => fun _ => 0
  | i :: rest, budget =>
    let amount := if l i < 0 then min (max 0 (cap i)) (max 0 budget / q.cost i) else 0
    Function.update (fill q l cap rest (budget - q.cost i * amount)) i amount

/-- Solve the sampled deterministic fractional knapsack. -/
noncomputable def allocation {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (z : State n) (η cap : Fin n → ℝ) (budget : ℝ) : Fin n → ℝ :=
  fill q (loss q V z η) cap (ratioOrder q V (loss q V z η)) budget

/-- A round records sampled efficiencies, allocations, and observations:
zero means absent, one success, and two failure. -/
abbrev Round (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → Fin 3)

/-- The complete history before decision period `t + 1`; coordinate `j` is period `j + 1`. -/
abbrev History (n t : ℕ) := Fin t → Round n

/-- Mobility turnover time, rounded upward to a whole number of periods. -/
noncomputable def turnover {n : ℕ} (q : Parameters n) (i : Fin n) : ℕ :=
  Nat.ceil (q.population i / ∑ j, q.flow j i)

/-- Post-action cap after `t` completed periods, used at decision `t + 1`. The test
`t ≤ j + m` selects periods `max(t - m + 1, 1)` through `t` without truncated-subtraction
errors. At the empty history the cap is one. -/
noncomputable def rollingCap {n t : ℕ} (q : Parameters n) (h : History n t)
    (i : Fin n) : ℝ :=
  1 - ∑ j ∈ Finset.univ.filter (fun j : Fin t => t ≤ j.val + turnover q i), (h j).2.1 i

/-- Histories with nonnegative controlled allocations and nonnegative remaining caps. -/
def ValidHistory {n t : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (h : History n t) : Prop :=
  (∀ j i, 0 ≤ (h j).2.1 i ∧ (i ∉ V → (h j).2.1 i = 0)) ∧
  (∀ i, 0 ≤ rollingCap q h i)

/-- Beta success parameter, initialized to one. -/
noncomputable def successes {n t : ℕ} (h : History n t) (i : Fin n) : ℕ :=
  1 + ∑ j, if (h j).2.2 i = 1 then 1 else 0

/-- Beta failure parameter, initialized to one. -/
noncomputable def failures {n t : ℕ} (h : History n t) (i : Fin n) : ℕ :=
  1 + ∑ j, if (h j).2.2 i = 2 then 1 else 0

/-- Independent Beta draws conditional on this complete history. -/
noncomputable def beliefLaw {n t : ℕ} (h : History n t) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => betaMeasure (successes h i) (failures h i))

/-- Independent Bernoulli observations conditional on the action; unvaccinated nodes have
no observation; one denotes success and two failure. -/
noncomputable def observationLaw {n : ℕ} (θ : Fin n → unitInterval)
    (x : Fin n → ℝ) : Measure (Fin n → Fin 3) :=
  Measure.pi (fun i => if 0 < x i then bernoulliMeasure (1) (2) (θ i)
    else Measure.dirac 0)

/-- The full conditional law of the next round: sample, allocate, then observe. -/
noncomputable def roundLaw {n t : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (θ : Fin n → unitInterval) (z : State n) (budget : ℝ)
    (h : History n t) : Measure (Round n) :=
  (beliefLaw h).bind (fun η =>
    let x := allocation q V z η (rollingCap q h) budget
    (observationLaw θ x).map (fun y => (η, x, y)))

/-- **Metapopulation SIRD Thompson-sampling allocation.** The expected unweighted sum of controlled
susceptible fractions is affine with coefficients `loss`, as in the source's displayed objective.
Its minimization is equivalent to fractional knapsack. At every period, the history-conditioned
policy is a Markov kernel with independent Beta draws, greedy sampled allocation, and
Bernoulli feedback. Greedy allocation minimizes the sampled objective and preserves the rolling
caps; success and failure parameters increase only for the corresponding observed outcomes.

Regions are finite, populations and costs positive, and both flow denominators positive.
The source's cost convention is the instance `q.cost = q.population`.
The zero-flow case needs a separate turnover convention. Compartment admissibility is an
explicit input condition, not a claim that arbitrary discrete rates preserve fractions.
Periods start at one. The displayed cap is interpreted after the period's action and used
for the next decision. Nonnegative loss items need not consume a budget constrained by `≤`.
For an efficiency law, coordinate integrability and means specify the expectation; independence
is needed only for the policy's conditional draws. State and budget dependence on history is
measurable. The existing SIR prerequisite is related by `sirdStep_eq_sirEuler`.

Sources: D. Rey, A. W. Hammad and M. Saberi, "Vaccine allocation policy optimization and budget
sharing mechanism using Thompson sampling", arXiv:2109.10004 (2021), §§3.2 and 4,
https://doi.org/10.48550/arXiv.2109.10004; published as "Vaccine allocation policy optimization
and budget sharing mechanism using reinforcement learning", Omega 115 (2023), 102783,
https://doi.org/10.1016/j.omega.2022.102783. -/
public theorem_wanted exists_thompsonSampling_allocation {n : ℕ} (q : Parameters n)
    (hq : Admissible q) (V : Finset (Fin n)) (θ : Fin n → unitInterval) :
    (∀ (z : State n), ValidState z →
      ∀ (μ : Measure (Fin n → ℝ)), IsProbabilityMeasure μ →
      (∀ i, Integrable (fun η => η i) μ) →
      (∀ i, ∫ η, η i ∂μ = (θ i : ℝ)) →
      (∀ᵐ η ∂μ, ∀ i, η i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ (cap : Fin n → ℝ) (budget : ℝ) (x : Fin n → ℝ), Feasible q V cap budget x →
        (∫ η, susceptibleCount q V z η x ∂μ) =
          susceptibleCount q V z (fun i => (θ i : ℝ)) (fun _ => 0) +
            objective V (loss q V z (fun i => (θ i : ℝ))) x ∧
        ((∀ y, Feasible q V cap budget y →
            (∫ η, susceptibleCount q V z η x ∂μ) ≤
              ∫ η, susceptibleCount q V z η y ∂μ) ↔
          ∀ y, Feasible q V cap budget y →
            objective V (loss q V z (fun i => (θ i : ℝ))) x ≤
              objective V (loss q V z (fun i => (θ i : ℝ))) y)) ∧
    (∀ (t : ℕ) (z : History n t → State n) (budget : History n t → ℝ),
      Measurable z → Measurable budget →
      ∃ κ : Kernel (History n t) (Round n), IsMarkovKernel κ ∧
        (∀ h, κ h = roundLaw q V θ (z h) (budget h) h) ∧
        ∀ h, ValidHistory q V h → ValidState (z h) → 0 ≤ budget h →
          ∀ η : Fin n → ℝ,
            let l := loss q V (z h) η
            let x := allocation q V (z h) η (rollingCap q h) (budget h)
            (ratioOrder q V l).Pairwise (fun i j => l i / q.cost i ≤ l j / q.cost j) ∧
            Feasible q V (rollingCap q h) (budget h) x ∧
            (∀ y, Feasible q V (rollingCap q h) (budget h) y →
              objective V l x ≤ objective V l y) ∧
            ∀ y : Fin n → Fin 3,
              ValidHistory q V (Fin.snoc h (η, x, y)) ∧
              (∀ i, successes (Fin.snoc h (η, x, y)) i = successes h i +
                (if y i = 1 then 1 else 0)) ∧
              (∀ i, failures (Fin.snoc h (η, x, y)) i = failures h i +
                (if y i = 2 then 1 else 0)))

end WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted
