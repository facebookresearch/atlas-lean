/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Wanted: assignment economy with coordination frictions

The queue model and the planner definitions of Shimer (2005), Sections II–III.
-/

@[expose] public section

open scoped BigOperators

namespace WantedExt.Economics.AssignmentEconomyWanted

/-- Worker index `m : Fin M` denotes source type `m.val + 1`; firm indices likewise.
Increasing production means nondecreasing production in each argument. -/
structure Economy (M N : ℕ) where
  workers_pos : 0 < M
  firms_pos : 0 < N
  workerMeasure : Fin M → ℝ
  firmMeasure : Fin N → ℝ
  production : Fin M → Fin N → ℝ
  workerMeasure_pos : ∀ m, 0 < workerMeasure m
  firmMeasure_pos : ∀ n, 0 < firmMeasure n
  production_nonneg : ∀ m n, 0 ≤ production m n
  production_worker_monotone : ∀ n, Monotone (fun m => production m n)
  production_firm_monotone : ∀ m, Monotone (production m)

/-- `none` represents an unmatched worker, the source's type zero. -/
def productionWithUnmatched {M N : ℕ} (E : Economy M N)
    (m : Option (Fin M)) (n : Fin N) : ℝ :=
  match m with
  | none => 0
  | some m => E.production m n

/-- Each worker makes one application, choosing a firm type with these probabilities. -/
def IsApplicationPolicy {M N : ℕ} (p : Fin M → Fin N → ℝ) : Prop :=
  (∀ m n, 0 ≤ p m n) ∧ ∀ m, ∑ n, p m n = 1

noncomputable def queuesFromPolicy {M N : ℕ} (E : Economy M N)
    (p : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  E.workerMeasure m * p m n / E.firmMeasure n

/-- At each firm type the counts have the prescribed Poisson laws, independently across
worker types. Nonnegative queues ensure that `Real.toNNReal` is the queue itself. -/
def IsApplicantProcess {M N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (q : Fin M → Fin N → ℝ)
    (counts : Fin M → Fin N → Ω → ℕ) : Prop :=
  (∀ m n, 0 ≤ q m n) ∧
    (∀ m n, ProbabilityTheory.HasLaw (counts m n)
      (ProbabilityTheory.poissonMeasure (Real.toNNReal (q m n))) P) ∧
    ∀ n, ProbabilityTheory.iIndepFun (fun m => counts m n) P

/-- Hiring type `m` means that it applies and no higher type applies. This uses the highest
worker type to break productivity ties; by monotonicity it is a most productive applicant. -/
def HiresType {M : ℕ} (counts : Fin M → ℕ) (m : Fin M) : Prop :=
  0 < counts m ∧ ∀ k, m < k → counts k = 0

/-- `cumulativeQueue q k n` is the source's `Q_{k+1,n}`. In particular `k = M` gives the
empty terminal sum `Q_{M+1,n} = 0`. -/
noncomputable def cumulativeQueue {M N : ℕ} (q : Fin M → Fin N → ℝ)
    (k : ℕ) (n : Fin N) : ℝ :=
  ∑ m : Fin M, if k ≤ m.val then q m n else 0

noncomputable def hiringProbability {M N : ℕ} (q : Fin M → Fin N → ℝ)
    (m : Fin M) (n : Fin N) : ℝ :=
  Real.exp (-cumulativeQueue q (m.val + 1) n) * (1 - Real.exp (-q m n))

noncomputable def aggregateOutput {M N : ℕ} (E : Economy M N)
    (q : Fin M → Fin N → ℝ) : ℝ :=
  ∑ n, E.firmMeasure n * ∑ m, hiringProbability q m n * E.production m n

/-- The marginal product of one application at one firm; it has no firm-measure factor. -/
noncomputable def marginalProduct {M N : ℕ} (E : Economy M N)
    (q : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  Real.exp (-cumulativeQueue q m.val n) * E.production m n -
    ∑ k : Fin M, if k < m then hiringProbability q k n * E.production k n else 0

/-- The three planner predicates, specified on every real queue array. -/
structure PlannerDefinitions {M N : ℕ} (E : Economy M N) where
  IsFeasible : (Fin M → Fin N → ℝ) → Prop
  IsSocialOptimum : (Fin M → Fin N → ℝ) → Prop
  SatisfiesComplementarySlackness : (Fin M → Fin N → ℝ) → (Fin M → ℝ) → Prop
  isFeasible_iff : ∀ q, IsFeasible q ↔
    (∀ m n, 0 ≤ q m n) ∧ ∀ m, ∑ n, E.firmMeasure n * q m n = E.workerMeasure m
  isSocialOptimum_iff : ∀ q, IsSocialOptimum q ↔
    IsFeasible q ∧ ∀ q', IsFeasible q' → aggregateOutput E q' ≤ aggregateOutput E q
  satisfiesComplementarySlackness_iff : ∀ q v, SatisfiesComplementarySlackness q v ↔
    (∀ m n, marginalProduct E q m n ≤ v m) ∧
      ∀ m n, 0 < q m n → v m = marginalProduct E q m n

/-- **Assignment economy with coordination frictions.** Define feasibility, social optimality
and complementary slackness by the resource equality, universal output comparison and marginal
product conditions in `PlannerDefinitions`, using the queue, hiring and output formulas above.
The economy has positive measures and nonnegative production nondecreasing in both types;
`Fin` indices are shifted by one relative to the source. Unmatched production is zero and the
terminal cumulative queue is an empty sum. Hiring selects the highest applicant type, also in
productivity ties. Shadow values range over all real vectors, with equality required only at
positive queues. These are definitions: no equivalence between optimality and slackness,
existence of an optimum, or uniqueness is asserted.

Source: R. Shimer, “The assignment of workers to jobs in an economy with coordination
frictions”, Journal of Political Economy 113(5):996–1025 (2005),
https://doi.org/10.1086/444551, Sections II–III, equations (1)–(4) and (6). -/
def_wanted assignmentEconomy (M N : ℕ) (E : Economy M N) : PlannerDefinitions E

end WantedExt.Economics.AssignmentEconomyWanted
