/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Revenue optima and dual upper certificates

A finite revenue program optimizes over joint lotteries and signed expected transfers. Its
attainable objective values are exactly the weighted payment totals of feasible direct
mechanisms. With probability weights these totals are expected revenues. A certificate writes
the objective as a linear combination of upper inequalities with nonnegative multipliers and
normalization equalities with unrestricted multipliers. No sign restriction on payments is needed.

Compare Cai, Devanur and Weinberg, *A Duality-Based Unified Approach to Bayesian Mechanism Design*,
[arXiv:1812.01577v1](https://arxiv.org/abs/1812.01577v1), §3, Figs. 1–2. Their dualization of the
interim IC constraints is over implementable reduced forms, whereas here the program has explicit
joint outcome columns, accommodates correlated types, and permits the use of simplex rows as well.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram

open Finset

variable {ι F : Type*} {Θ : ι → Type*}

/-- Objective values attained by primal points satisfying `feasible`. -/
def primalRevenues [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)] (p : ((i : ι) → Θ i) → ℝ)
    (feasible : Point Θ F → Prop) : Set ℝ :=
  {R | ∃ x, feasible x ∧ revenueRow p x = R}

variable [Fintype F] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]

/-- The `p`-weighted payment totals of DSIC, ex-post IR direct mechanisms. These are expected
revenues when the weights are nonnegative and sum to one. -/
def exPostRevenues (v : ∀ i, Θ i → F → ℝ) (p : ((i : ι) → Θ i) → ℝ) : Set ℝ :=
  {R | ∃ m, IsDominantStrategyIncentiveCompatible (utility v) m ∧ IsExPostIR v m ∧
    expectedRevenue p m = R}

/-- Revenues of actual BIC, interim IR direct mechanisms under the joint law `p`. -/
def bayesRevenues [∀ i, DecidableEq (Θ i)] (v : ∀ i, Θ i → F → ℝ)
    (p : ((i : ι) → Θ i) → ℝ) (hp : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1) : Set ℝ :=
  {R | ∃ m, IsBayesIncentiveCompatible p hp hp1 (fun i b ↦ utility v i (b i)) m ∧
    IsInterimIR v p m ∧ expectedRevenue p m = R}

/-- The supremum of `exPostRevenues v p`, i.e. DSIC, ex-post IR optimal expected revenue when
`p` is a probability law. See `isLUB_exPostOPT` for conditions under which this is a real
least upper bound. -/
def exPostOPT (v : ∀ i, Θ i → F → ℝ) (p : ((i : ι) → Θ i) → ℝ) : ℝ :=
  sSup (exPostRevenues v p)

/-- BIC, interim IR optimal revenue, defined as the supremum of mechanism revenues. -/
def bayesOPT [∀ i, DecidableEq (Θ i)] (v : ∀ i, Θ i → F → ℝ)
    (p : ((i : ι) → Θ i) → ℝ) (hp : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1) : ℝ :=
  sSup (bayesRevenues v p hp hp1)

/-- The ex-post LP and feasible direct mechanisms attain the same `p`-weighted payment totals. -/
theorem primalRevenues_exPost (v : ∀ i, Θ i → F → ℝ) (p : ((i : ι) → Θ i) → ℝ) :
    primalRevenues p (ExPostFeasible v) = exPostRevenues v p :=
  Set.ext fun R ↦ exists_exPostFeasible_revenue_iff v p R

/-- Extraction and reconstruction identify the Bayesian revenue sets for any joint law. -/
theorem primalRevenues_bayes [∀ i, DecidableEq (Θ i)] (v : ∀ i, Θ i → F → ℝ)
    (p : ((i : ι) → Θ i) → ℝ) (hp : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1) :
    primalRevenues p (BayesFeasible v p) = bayesRevenues v p hp hp1 :=
  Set.ext fun R ↦ exists_bayesFeasible_revenue_iff v p hp hp1 R

/-- The ex-post LP and feasible direct mechanisms have the same supremum of
`p`-weighted payment totals. This is an equality of real `sSup` values, not an assertion that
the set is nonempty or bounded above. -/
theorem exPostOPT_eq_sSup (v : ∀ i, Θ i → F → ℝ) (p : ((i : ι) → Θ i) → ℝ) :
    exPostOPT v p = sSup (primalRevenues p (ExPostFeasible v)) := by
  rw [primalRevenues_exPost, exPostOPT]

/-- The Bayesian LP and BIC, interim IR mechanisms have equal real `sSup` values.
See `isLUB_bayesOPT` for the least-upper-bound statement. -/
theorem bayesOPT_eq_sSup [∀ i, DecidableEq (Θ i)] (v : ∀ i, Θ i → F → ℝ)
    (p : ((i : ι) → Θ i) → ℝ) (hp : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1) :
    bayesOPT v p hp hp1 = sSup (primalRevenues p (BayesFeasible v p)) := by
  rw [primalRevenues_bayes v p hp hp1, bayesOPT]

/-- Index an event inequality by a report profile, a finite set of outcomes, and a choice
of lower (`nonneg`) or upper (`capacity`) bound. -/
inductive SimplexUpperRow (Θ : ι → Type*) (F : Type*) where
  | nonneg (b : (i : ι) → Θ i) (event : Finset F)
  | capacity (b : (i : ι) → Θ i) (event : Finset F)

namespace SimplexUpperRow

/-- At the indexed profile, `nonneg` gives minus the sum of the event coordinates,
and `capacity` gives their sum. -/
def lhs : SimplexUpperRow Θ F → (Point Θ F →ₗ[ℝ] ℝ)
  | .nonneg b event => -(∑ a ∈ event, probability b a)
  | .capacity b event => ∑ a ∈ event, probability b a

/-- The right-hand side is `0` for `nonneg` and `1` for `capacity`. -/
def rhs : SimplexUpperRow Θ F → ℝ
  | .nonneg .. => 0
  | .capacity .. => 1

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)] in
/-- Both types of event row follow from the simplex; the LP feasible set is unchanged. -/
theorem valid {x : Point Θ F} (hx : SimplexFeasible x) (r : SimplexUpperRow Θ F) :
    r.lhs x ≤ r.rhs := by
  cases r with
  | nonneg b event =>
    simpa [lhs, rhs, LinearMap.sum_apply] using
      (Finset.sum_nonneg (s := event) (fun a _ ↦ (hx b).1 a))
  | capacity b event =>
    simp only [lhs, rhs, LinearMap.sum_apply]
    calc ∑ a ∈ event, probability b a x ≤ ∑ a, probability b a x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ ↦ (hx b).1 a)
      _ = 1 := by simpa [massRow, LinearMap.sum_apply] using (hx b).2

end SimplexUpperRow

/-- Index an ex-post inequality: an event row, an IC row at a bidder, profile and alternative
report, or an IR row at a bidder and profile. -/
inductive ExPostUpperRow (Θ : ι → Type*) (F : Type*) where
  | simplex (r : SimplexUpperRow Θ F)
  | ic (i : ι) (b : (j : ι) → Θ j) (r : Θ i)
  | ir (i : ι) (b : (j : ι) → Θ j)

namespace ExPostUpperRow

/-- The event functional for `simplex`, deviation minus truthful utility at the fixed profile
for `ic`, or negative truthful utility at that profile for `ir`. -/
def lhs (v : ∀ i, Θ i → F → ℝ) : ExPostUpperRow Θ F → (Point Θ F →ₗ[ℝ] ℝ)
  | .simplex r => r.lhs
  | .ic i b r => dsicRow v i b r
  | .ir i b => exPostIRRow v i b

/-- The event bound for `simplex` and `0` for both `ic` and `ir`. -/
def rhs : ExPostUpperRow Θ F → ℝ
  | .simplex r => r.rhs
  | _ => 0

omit [Fintype ι] [∀ i, Fintype (Θ i)] in
/-- Every listed ex-post upper row is valid on the primal program. -/
theorem valid {v : ∀ i, Θ i → F → ℝ} {x : Point Θ F} (hx : ExPostFeasible v x)
    (r : ExPostUpperRow Θ F) : lhs v r x ≤ r.rhs :=
  match r with
  | .simplex r => r.valid hx.1
  | .ic i b r => hx.2.1 i b r
  | .ir i b => hx.2.2 i b

end ExPostUpperRow

/-- Index a Bayesian inequality: an event row, an IC row at a bidder, true type and alternative
report, or an IR row at a bidder and true type. -/
inductive BayesUpperRow (Θ : ι → Type*) (F : Type*) where
  | simplex (r : SimplexUpperRow Θ F)
  | ic (i : ι) (t r : Θ i)
  | ir (i : ι) (t : Θ i)

namespace BayesUpperRow

/-- The event functional for `simplex`. For `ic` and `ir`, sum deviation minus truthful
utility or negative truthful utility, respectively, on the indexed true-type slice, weighted
by `p` at the true profile without normalizing. -/
def lhs [∀ i, DecidableEq (Θ i)] (v : ∀ i, Θ i → F → ℝ) (p : ((i : ι) → Θ i) → ℝ) :
    BayesUpperRow Θ F → (Point Θ F →ₗ[ℝ] ℝ)
  | .simplex r => r.lhs
  | .ic i t r => bicRow v p i t r
  | .ir i t => interimIRRow v p i t

/-- The event bound for `simplex` and `0` for both `ic` and `ir`. -/
def rhs : BayesUpperRow Θ F → ℝ
  | .simplex r => r.rhs
  | _ => 0

/-- Every listed Bayesian upper row is valid on the primal program. -/
theorem valid [∀ i, DecidableEq (Θ i)] {v : ∀ i, Θ i → F → ℝ}
    {p : ((i : ι) → Θ i) → ℝ} {x : Point Θ F} (hx : BayesFeasible v p x)
    (r : BayesUpperRow Θ F) : lhs v p r x ≤ r.rhs :=
  match r with
  | .simplex r => r.valid hx.1
  | .ic i t r => hx.2.1 i t r
  | .ir i t => hx.2.2 i t

end BayesUpperRow

/-- A dual upper certificate: nonnegative weights on chosen inequalities, signed weights on the
normalization equalities, and exact equality of linear coefficients with the objective. -/
structure UpperCertificate {R : Type*} (lhs : R → (Point Θ F →ₗ[ℝ] ℝ))
    (objective : Point Θ F →ₗ[ℝ] ℝ) where
  /-- Number of selected upper rows, allowing zeros and repetitions. -/
  size : ℕ
  /-- Upper rows selected by the certificate. -/
  row : Fin size → R
  /-- Each inequality's multiplier. -/
  weight : Fin size → ℝ
  /-- Upper inequalities may not be multiplied by negative numbers. -/
  weight_nonneg : ∀ j, 0 ≤ weight j
  /-- Each normalization equality's multiplier, with no sign restriction. -/
  massWeight : ((i : ι) → Θ i) → ℝ
  /-- Coefficient equality includes every signed payment coordinate. -/
  stationarity : objective =
    (∑ j, weight j • lhs (row j)) + ∑ b, massWeight b • massRow b

namespace UpperCertificate

/-- The objective of a dual certificate: the weighted right-hand sides. -/
def bound {R : Type*} {lhs : R → (Point Θ F →ₗ[ℝ] ℝ)} {objective : Point Θ F →ₗ[ℝ] ℝ}
    (C : UpperCertificate lhs objective) (rhs : R → ℝ) : ℝ :=
  (∑ j, C.weight j * rhs (C.row j)) + ∑ b, C.massWeight b

/-- If a point is simplex-feasible and satisfies every upper inequality, its objective is
at most the certificate's weighted right-hand-side bound. -/
theorem objective_le_bound {R : Type*} {lhs : R → (Point Θ F →ₗ[ℝ] ℝ)}
    {objective : Point Θ F →ₗ[ℝ] ℝ} (C : UpperCertificate lhs objective) (rhs : R → ℝ)
    {x : Point Θ F} (hx : SimplexFeasible x) (hrows : ∀ r, lhs r x ≤ rhs r) :
    objective x ≤ C.bound rhs := by
  have he := congrArg (fun f : Point Θ F →ₗ[ℝ] ℝ ↦ f x) C.stationarity
  rw [he]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, bound]
  simp only [(hx _).2, mul_one]
  exact add_le_add (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hrows (C.row j)) (C.weight_nonneg j)) le_rfl

end UpperCertificate

/-- An ex-post certificate bounds the `p`-weighted payment total of every feasible point. -/
theorem exPost_revenue_le_bound {v : ∀ i, Θ i → F → ℝ} {p : ((i : ι) → Θ i) → ℝ}
    (C : UpperCertificate (ExPostUpperRow.lhs v) (revenueRow p))
    {x : Point Θ F} (hx : ExPostFeasible v x) :
    revenueRow p x ≤ C.bound ExPostUpperRow.rhs :=
  C.objective_le_bound _ hx.1 (ExPostUpperRow.valid hx)

/-- A Bayesian certificate bounds the `p`-weighted payment total of every feasible point for
the same profile weights `p`. -/
theorem bayes_revenue_le_bound [∀ i, DecidableEq (Θ i)] {v : ∀ i, Θ i → F → ℝ}
    {p : ((i : ι) → Θ i) → ℝ} (C : UpperCertificate (BayesUpperRow.lhs v p) (revenueRow p))
    {x : Point Θ F} (hx : BayesFeasible v p x) :
    revenueRow p x ≤ C.bound BayesUpperRow.rhs :=
  C.objective_le_bound _ hx.1 (BayesUpperRow.valid hx)

/-- If a feasible ex-post point matches a certificate, its weighted payment total is the greatest
among all feasible direct mechanisms. -/
theorem exPost_isGreatest_of_certificate {v : ∀ i, Θ i → F → ℝ} {p : ((i : ι) → Θ i) → ℝ}
    (C : UpperCertificate (ExPostUpperRow.lhs v) (revenueRow p))
    {x : Point Θ F} (hx : ExPostFeasible v x) (heq : revenueRow p x = C.bound ExPostUpperRow.rhs) :
    IsGreatest (exPostRevenues v p) (revenueRow p x) := by
  rw [← primalRevenues_exPost]
  refine ⟨⟨x, hx, rfl⟩, ?_⟩
  rintro R ⟨y, hy, rfl⟩
  exact (exPost_revenue_le_bound C hy).trans_eq heq.symm

/-- A feasible Bayesian primal point matching a certificate attains mechanism OPT. -/
theorem bayes_isGreatest_of_certificate [∀ i, DecidableEq (Θ i)] {v : ∀ i, Θ i → F → ℝ}
    {p : ((i : ι) → Θ i) → ℝ} (hp : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1)
    (C : UpperCertificate (BayesUpperRow.lhs v p) (revenueRow p))
    {x : Point Θ F} (hx : BayesFeasible v p x) (heq : revenueRow p x = C.bound BayesUpperRow.rhs) :
    IsGreatest (bayesRevenues v p hp hp1) (revenueRow p x) := by
  rw [← primalRevenues_bayes v p hp hp1]
  refine ⟨⟨x, hx, rfl⟩, ?_⟩
  rintro R ⟨y, hy, rfl⟩
  exact (bayes_revenue_le_bound C hy).trans_eq heq.symm

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)] in
private theorem expectedValue_le_sum_abs (v : ∀ i, Θ i → F → ℝ) (i : ι) (t : Θ i)
    (q : Convexity.StdSimplex ℝ F) :
    expectedValue v i t q ≤ ∑ a, |v i t a| := by
  apply Finset.sum_le_sum
  intro a _
  calc v i t a * q.weights a ≤ |v i t a| * q.weights a :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (q.weights_nonneg a)
    _ ≤ |v i t a| := by
      simpa using mul_le_mul_of_nonneg_left (q.weights_apply_le_one a) (abs_nonneg (v i t a))

private theorem expectedRevenue_le_of_totalUtility_nonneg (v : ∀ i, Θ i → F → ℝ)
    (p : ((i : ι) → Θ i) → ℝ) (hp : ∀ b, 0 ≤ p b) (m : Mechanism Θ F)
    (h : 0 ≤ ∑ b, p b * ∑ i, utility v i (b i) (m b)) :
    expectedRevenue p m ≤ ∑ b, p b * ∑ i, ∑ a, |v i (b i) a| := by
  simp only [utility, Taxation.quasilinearUtility, Finset.sum_sub_distrib, mul_sub] at h
  unfold expectedRevenue
  exact (sub_nonneg.mp h).trans <| Finset.sum_le_sum fun b _ ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      expectedValue_le_sum_abs v i (b i) (m b).1) (hp b)

/-- With nonnegative weights, ex-post IR bounds the weighted payment totals from above. -/
theorem exPostRevenues_bddAbove (v : ∀ i, Θ i → F → ℝ) (p : ((i : ι) → Θ i) → ℝ)
    (hp : ∀ b, 0 ≤ p b) : BddAbove (exPostRevenues v p) := by
  refine ⟨∑ b, p b * ∑ i, ∑ a, |v i (b i) a|, ?_⟩
  rintro R ⟨m, _, hir, rfl⟩
  exact expectedRevenue_le_of_totalUtility_nonneg v p hp m <|
    Finset.sum_nonneg fun b _ ↦ mul_nonneg (hp b) (Finset.sum_nonneg fun i _ ↦ hir i b)

/-- Interim IR gives an upper bound on expected total payment under the joint law. -/
theorem bayesRevenues_bddAbove [∀ i, DecidableEq (Θ i)] (v : ∀ i, Θ i → F → ℝ)
    (p : ((i : ι) → Θ i) → ℝ) (hp : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1) :
    BddAbove (bayesRevenues v p hp hp1) := by
  refine ⟨∑ b, p b * ∑ i, ∑ a, |v i (b i) a|, ?_⟩
  rintro R ⟨m, _, hir, rfl⟩
  apply expectedRevenue_le_of_totalUtility_nonneg v p hp m
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro i _
  have h := Finset.sum_nonneg (s := (Finset.univ : Finset (Θ i))) (fun t _ ↦ hir i t)
  simp only [interimUtility, Finset.sum_filter] at h
  rw [Finset.sum_comm] at h
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h

omit [Fintype ι] [∀ i, Fintype (Θ i)] in
private theorem exPostFeasible_nonempty [Nonempty F] [∀ i, Finite (Θ i)]
    (v : ∀ i, Θ i → F → ℝ) : ∃ x, ExPostFeasible v x := by
  classical
  let : ∀ i, Fintype (Θ i) := fun _ ↦ Fintype.ofFinite _
  -- A constant outcome and a sufficient subsidy are feasible even for signed valuations.
  let a : F := Classical.choice inferInstance
  let m : Mechanism Θ F := fun _ ↦ (.single a, fun i ↦ -(∑ t : Θ i, |v i t a|))
  refine ⟨ofMechanism m, (exPostFeasible_ofMechanism_iff v m).mpr ⟨?_, ?_⟩⟩
  · intro i b r
    exact le_rfl
  · intro i b
    have h : |v i (b i) a| ≤ ∑ t, |v i t a| :=
      Finset.single_le_sum (fun t _ ↦ abs_nonneg (v i t a)) (Finset.mem_univ (b i))
    have hv : -(∑ t, |v i t a|) ≤ v i (b i) a := (neg_le_neg h).trans (neg_abs_le _)
    simpa [m, utility, Taxation.quasilinearUtility, expectedValue, Finsupp.single_apply,
      mul_ite] using (sub_nonneg.mpr hv)

/-- With a nonempty outcome space and nonnegative weights, `exPostOPT` is the least upper bound
of the weighted payment totals. -/
theorem isLUB_exPostOPT [Nonempty F] (v : ∀ i, Θ i → F → ℝ)
    (p : ((i : ι) → Θ i) → ℝ) (hp : ∀ b, 0 ≤ p b) :
    IsLUB (exPostRevenues v p) (exPostOPT v p) := by
  apply isLUB_csSup _ (exPostRevenues_bddAbove v p hp)
  rw [← primalRevenues_exPost]
  obtain ⟨x, hx⟩ := exPostFeasible_nonempty v
  exact ⟨revenueRow p x, x, hx, rfl⟩

/-- With a nonempty outcome space the Bayesian OPT is a genuine real supremum as well. -/
theorem isLUB_bayesOPT [Nonempty F] [∀ i, DecidableEq (Θ i)] (v : ∀ i, Θ i → F → ℝ)
    (p : ((i : ι) → Θ i) → ℝ) (hp : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1) :
    IsLUB (bayesRevenues v p hp hp1) (bayesOPT v p hp hp1) := by
  apply isLUB_csSup _ (bayesRevenues_bddAbove v p hp hp1)
  rw [← primalRevenues_bayes v p hp hp1]
  obtain ⟨x, hx⟩ := exPostFeasible_nonempty v
  exact ⟨revenueRow p x, x, bayesFeasible_of_exPostFeasible v p hp hp1 hx, rfl⟩

/-- With a nonempty outcome space and nonnegative weights, a certificate bounds the ex-post
weighted payment supremum even without an attaining point. -/
theorem exPostOPT_le_bound [Nonempty F] {v : ∀ i, Θ i → F → ℝ}
    {p : ((i : ι) → Θ i) → ℝ} (hp : ∀ b, 0 ≤ p b)
    (C : UpperCertificate (ExPostUpperRow.lhs v) (revenueRow p)) :
    exPostOPT v p ≤ C.bound ExPostUpperRow.rhs := by
  apply (isLUB_exPostOPT v p hp).2
  rw [← primalRevenues_exPost]
  rintro R ⟨x, hx, rfl⟩
  exact exPost_revenue_le_bound C hx

/-- With a nonempty outcome space, a certificate upper-bounds the Bayesian mechanism supremum
under the joint law. -/
theorem bayesOPT_le_bound [Nonempty F] [∀ i, DecidableEq (Θ i)] {v : ∀ i, Θ i → F → ℝ}
    {p : ((i : ι) → Θ i) → ℝ} (hp : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1)
    (C : UpperCertificate (BayesUpperRow.lhs v p) (revenueRow p)) :
    bayesOPT v p hp hp1 ≤ C.bound BayesUpperRow.rhs := by
  apply (isLUB_bayesOPT v p hp hp1).2
  rw [← primalRevenues_bayes v p hp hp1]
  rintro R ⟨x, hx, rfl⟩
  exact bayes_revenue_le_bound C hx

end MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram
