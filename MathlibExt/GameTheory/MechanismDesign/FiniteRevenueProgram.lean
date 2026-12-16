/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.TaxationPrinciple
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Algebra.Module.Pi

/-!
# Finite direct-mechanism revenue programs

The columns at each report are probabilities of **whole feasible outcomes** and signed expected
payments to the seller. One draw selects an element of `F`, not an independent outcome for each
bidder. For example, `F` can be the type of item-to-optional-owner maps, or a subtype imposing
additional feasibility constraints. A payment column can be implemented by charging its amount
regardless of the lottery draw. Ex-post IR and DSIC compare utilities in expectation over that
lottery, with the profile fixed; this is neither outcome-by-outcome IR nor universal truthfulness.

Compare Cai, Devanur and Weinberg, *A Duality-Based Unified Approach to Bayesian Mechanism Design*,
[arXiv:1812.01577v1](https://arxiv.org/abs/1812.01577v1), §3, Figures 1 and 2. Figure 1
optimizes an implementable reduced form under independent buyers, with opt-out as an extra report.
Feasibility here is explicit over ex-post outcomes, the prior can be any joint law, and IR is a
separate row with outside utility zero. Figure 2 dualizes the interim incentive rows; this file
constructs and verifies the primal rows, not that partial dual. Atlas's
`LPCertificate.feasible_pair_equal_objectives_optimal` requires nonnegative columns and only
upper inequalities: applying it here requires splitting signed payments and replacing each
simplex equality with two inequalities.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram

open Finset

variable {ι F : Type*} {Θ : ι → Type*}

/-- The unrestricted coordinates of a primal point, with an outcome or payment column
for each report profile. -/
abbrev Point (Θ : ι → Type*) (F : Type*) := (((i : ι) → Θ i) × (F ⊕ ι)) → ℝ

/-- A joint lottery on `F` and a payment vector, interpreted as constant across the draw. -/
abbrev LotteryOutcome (ι F : Type*) := Convexity.StdSimplex ℝ F × (ι → ℝ)

/-- For every report, a lottery supported on feasible outcomes and its expected payments. -/
abbrev Mechanism (Θ : ι → Type*) (F : Type*) := ((i : ι) → Θ i) → LotteryOutcome ι F

/-- One probability column. -/
noncomputable def probability (b : (i : ι) → Θ i) (a : F) : Point Θ F →ₗ[ℝ] ℝ :=
  LinearMap.proj (b, Sum.inl a)

/-- One free (signed) expected payment column. -/
noncomputable def payment (b : (i : ι) → Θ i) (i : ι) : Point Θ F →ₗ[ℝ] ℝ :=
  LinearMap.proj (b, Sum.inr i)

variable [Fintype F]

/-- Simplex normalization row for a report profile (right-hand side `1`). -/
noncomputable def massRow (b : (i : ι) → Θ i) : Point Θ F →ₗ[ℝ] ℝ :=
  ∑ a : F, probability b a

/-- Every report, including those outside the prior's support, must specify a joint lottery. -/
def SimplexFeasible (x : Point Θ F) : Prop :=
  ∀ b, (∀ a, 0 ≤ probability b a x) ∧ massRow b x = 1

/-- Extract the probability and payment coordinates of a direct mechanism. -/
def ofMechanism (m : Mechanism Θ F) : Point Θ F :=
  fun (b, c) ↦ c.elim (m b).1.weights (m b).2

/-- A direct mechanism supplies normalized nonnegative probability coordinates. -/
theorem simplexFeasible_ofMechanism (m : Mechanism Θ F) : SimplexFeasible (ofMechanism m) := by
  intro b
  exact ⟨(m b).1.weights_nonneg, by simp [massRow, LinearMap.sum_apply, probability, ofMechanism]⟩

/-- Reconstruct the joint lottery at each report and use the payment columns as constant charges. -/
noncomputable def toMechanism (x : Point Θ F) (hx : SimplexFeasible x) : Mechanism Θ F :=
  fun b ↦ (⟨Finsupp.equivFunOnFinite.symm (fun a ↦ probability b a x),
    fun a ↦ by simpa using (hx b).1 a,
    by
      simpa [Finsupp.sum_fintype, massRow, LinearMap.sum_apply] using (hx b).2⟩,
    fun i ↦ payment b i x)

@[simp] theorem toMechanism_weight (x : Point Θ F) (hx : SimplexFeasible x)
    (b : (i : ι) → Θ i) (a : F) : (toMechanism x hx b).1.weights a = probability b a x := by
  simp [toMechanism]

@[simp] theorem toMechanism_payment (x : Point Θ F) (hx : SimplexFeasible x)
    (b : (i : ι) → Θ i) (i : ι) : (toMechanism x hx b).2 i = payment b i x := rfl

/-- Reconstructing and extracting returns every primal coordinate. -/
@[simp] theorem ofMechanism_toMechanism (x : Point Θ F) (hx : SimplexFeasible x) :
    ofMechanism (toMechanism x hx) = x := by
  funext c
  obtain ⟨b, a | i⟩ := c
  · exact toMechanism_weight x hx b a
  · rfl

/-- Extracting and reconstructing returns the same direct mechanism. -/
@[simp] theorem toMechanism_ofMechanism (m : Mechanism Θ F) :
    toMechanism (ofMechanism m) (simplexFeasible_ofMechanism m) = m := by
  funext b
  refine Prod.ext (Convexity.StdSimplex.ext (Finsupp.ext fun a ↦ ?_)) (funext fun _ ↦ rfl)
  exact toMechanism_weight (ofMechanism m) (simplexFeasible_ofMechanism m) b a

/-- Expected value at a joint lottery, for the bidder's true type. -/
noncomputable def expectedValue (v : ∀ i, Θ i → F → ℝ) (i : ι) (t : Θ i)
    (q : Convexity.StdSimplex ℝ F) : ℝ := ∑ a, v i t a * q.weights a

/-- Quasilinear utility in expectation over the allocation lottery. -/
noncomputable def utility (v : ∀ i, Θ i → F → ℝ) : ∀ i, Θ i → LotteryOutcome ι F → ℝ :=
  Taxation.quasilinearUtility (expectedValue v)

/-- Charging the stated payment on every draw gives the same expected utility as the
quasilinear utility of the lottery and payment pair. -/
theorem utility_eq_sum_realizedUtility (v : ∀ i, Θ i → F → ℝ) (i : ι) (t : Θ i)
    (o : LotteryOutcome ι F) :
    utility v i t o = ∑ a, (v i t a - o.2 i) * o.1.weights a := by
  simp only [utility, Taxation.quasilinearUtility, expectedValue, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Convexity.StdSimplex.total_of_fintype, mul_one]

/-- Utility coefficients at report `b`: the true type's values on the probability columns,
minus the bidder's own payment column. -/
noncomputable def utilityRow (v : ∀ i, Θ i → F → ℝ) (i : ι) (t : Θ i)
    (b : (j : ι) → Θ j) : Point Θ F →ₗ[ℝ] ℝ :=
  (∑ a, v i t a • probability b a) - payment b i

/-- The utility row evaluates to the value-weighted sum of the outcome coordinates minus the
bidder's payment coordinate. At a simplex-feasible point this is expected utility
(`utilityRow_ofMechanism`); at other points the coordinates need not be probabilities. -/
theorem utilityRow_apply (v : ∀ i, Θ i → F → ℝ) (i : ι) (t : Θ i)
    (b : (j : ι) → Θ j) (x : Point Θ F) :
    utilityRow v i t b x = (∑ a, v i t a * probability b a x) - payment b i x := by
  simp [utilityRow, LinearMap.sum_apply, smul_eq_mul]

@[simp] theorem utilityRow_ofMechanism (v : ∀ i, Θ i → F → ℝ) (i : ι) (t : Θ i)
    (b : (j : ι) → Θ j) (m : Mechanism Θ F) :
    utilityRow v i t b (ofMechanism m) = utility v i t (m b) := by
  simp [utilityRow_apply, probability, payment, ofMechanism, utility,
    Taxation.quasilinearUtility, expectedValue]

/-- Profilewise individual rationality against outside utility zero (in expectation). -/
def IsExPostIR (v : ∀ i, Θ i → F → ℝ) (m : Mechanism Θ F) : Prop :=
  ∀ i b, 0 ≤ utility v i (b i) (m b)

variable [DecidableEq ι]

/-- DSIC row, in upper-inequality form: deviation minus truth, at the same true type. -/
noncomputable def dsicRow (v : ∀ i, Θ i → F → ℝ) (i : ι) (b : (j : ι) → Θ j)
    (r : Θ i) : Point Θ F →ₗ[ℝ] ℝ :=
  utilityRow v i (b i) (Function.update b i r) - utilityRow v i (b i) b

/-- Ex-post IR row, in upper-inequality form: the negative of truthful utility. -/
noncomputable def exPostIRRow (v : ∀ i, Θ i → F → ℝ) (i : ι)
    (b : (j : ι) → Θ j) : Point Θ F →ₗ[ℝ] ℝ := -utilityRow v i (b i) b

/-- Feasibility of the ex-post linear program: at every report profile the outcome coordinates
are nonnegative and sum to one (payments are signed), and at every profile every pointwise
deviation-minus-truth row and every negative truthful utility row is at most zero, including
at profiles of prior mass zero. The objective is to maximize `revenueRow`. -/
def ExPostFeasible (v : ∀ i, Θ i → F → ℝ) (x : Point Θ F) : Prop :=
  SimplexFeasible x ∧ (∀ i b r, dsicRow v i b r x ≤ 0) ∧
    (∀ i b, exPostIRRow v i b x ≤ 0)

/-- The ex-post LP accepts a mechanism's coordinates exactly when it is DSIC and ex-post IR. -/
theorem exPostFeasible_ofMechanism_iff (v : ∀ i, Θ i → F → ℝ) (m : Mechanism Θ F) :
    ExPostFeasible v (ofMechanism m) ↔
      IsDominantStrategyIncentiveCompatible (utility v) m ∧ IsExPostIR v m := by
  simp [ExPostFeasible, simplexFeasible_ofMechanism, dsicRow, exPostIRRow,
    IsDominantStrategyIncentiveCompatible, IsExPostIR]

/-- At fixed rival reports, an ex-post feasible point induces a taxation menu on joint lotteries. -/
theorem exPostFeasible_hasTaxationMenus (v : ∀ i, Θ i → F → ℝ) {x : Point Θ F}
    (hx : ExPostFeasible v x) :
    Taxation.HasTaxationMenus (expectedValue v) (fun b ↦ (toMechanism x hx.1 b).1)
      (fun b ↦ (toMechanism x hx.1 b).2) := by
  apply Taxation.taxationPrinciple_iff.mp
  exact ((exPostFeasible_ofMechanism_iff v (toMechanism x hx.1)).mp
    (by simpa using hx)).1

variable [Fintype ι] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)]

/-- Truthful interim individual rationality, evaluated on the type's unnormalized joint slice. -/
def IsInterimIR (v : ∀ i, Θ i → F → ℝ) (p : ((j : ι) → Θ j) → ℝ)
    (m : Mechanism Θ F) : Prop :=
  ∀ i t, 0 ≤ interimUtility p (fun j b ↦ utility v j (b j)) i t m

/-- Sum the report-dependent utility rows over the truthful type's slice, weighted by `p` at the
true profile (never at the deviating report profile), without dividing by the slice mass. For
a prior and a type of positive slice mass, this is slice mass times the conditional average,
not the conditional average itself. -/
noncomputable def sliceUtilityRow (v : ∀ i, Θ i → F → ℝ)
    (p : ((j : ι) → Θ j) → ℝ) (i : ι) (t : Θ i) (r : ((j : ι) → Θ j) → ((j : ι) → Θ j)) :
    Point Θ F →ₗ[ℝ] ℝ :=
  ∑ b ∈ univ.filter (fun b : (j : ι) → Θ j ↦ b i = t), p b • utilityRow v i (b i) (r b)

private theorem sliceUtilityRow_ofMechanism (v : ∀ i, Θ i → F → ℝ)
    (p : ((j : ι) → Θ j) → ℝ) (i : ι) (t : Θ i) (r : ((j : ι) → Θ j) → ((j : ι) → Θ j))
    (m : Mechanism Θ F) :
    sliceUtilityRow v p i t r (ofMechanism m) =
      interimUtility p (fun j b ↦ utility v j (b j)) i t (m ∘ r) := by
  simp [sliceUtilityRow, interimUtility, LinearMap.sum_apply, smul_eq_mul]

/-- Bayesian IC row: sum the deviation-minus-truth utilities on the true type's joint slice. -/
noncomputable def bicRow (v : ∀ i, Θ i → F → ℝ) (p : ((j : ι) → Θ j) → ℝ)
    (i : ι) (t r : Θ i) : Point Θ F →ₗ[ℝ] ℝ :=
  sliceUtilityRow v p i t (fun b ↦ Function.update b i r) - sliceUtilityRow v p i t id

/-- Interim IR row: the negative of the truthful type's weighted utility. -/
noncomputable def interimIRRow (v : ∀ i, Θ i → F → ℝ) (p : ((j : ι) → Θ j) → ℝ)
    (i : ι) (t : Θ i) : Point Θ F →ₗ[ℝ] ℝ := -sliceUtilityRow v p i t id

/-- The BIC row is the sum of pointwise deviation rows weighted by `p` at the true profile. -/
theorem bicRow_eq_sum_dsicRow (v : ∀ i, Θ i → F → ℝ) (p : ((j : ι) → Θ j) → ℝ)
    (i : ι) (t r : Θ i) : bicRow v p i t r =
      ∑ b ∈ univ.filter (fun b : (j : ι) → Θ j ↦ b i = t), p b • dsicRow v i b r := by
  simp only [bicRow, sliceUtilityRow, dsicRow, smul_sub, Finset.sum_sub_distrib, id_eq]

/-- The interim IR row is the sum of pointwise IR rows weighted by `p` at the true profile. -/
theorem interimIRRow_eq_sum_exPostIRRow (v : ∀ i, Θ i → F → ℝ) (p : ((j : ι) → Θ j) → ℝ)
    (i : ι) (t : Θ i) : interimIRRow v p i t =
      ∑ b ∈ univ.filter (fun b : (j : ι) → Θ j ↦ b i = t), p b • exPostIRRow v i b := by
  simp only [interimIRRow, sliceUtilityRow, exPostIRRow, smul_neg, Finset.sum_neg_distrib, id_eq]

/-- Feasibility of the Bayesian linear program for the joint prior `p`: at every report profile
the outcome coordinates are nonnegative and sum to one (payments are signed), and for every
bidder and true type the unnormalized, `p`-weighted sums over that type's slice of the
deviation-minus-truth rows and of the negative truthful utility rows are at most zero. A profile
of prior mass zero contributes nothing to these sums. The objective is to maximize `revenueRow`.
-/
def BayesFeasible (v : ∀ i, Θ i → F → ℝ) (p : ((j : ι) → Θ j) → ℝ) (x : Point Θ F) : Prop :=
  SimplexFeasible x ∧ (∀ i t r, bicRow v p i t r x ≤ 0) ∧
    (∀ i t, interimIRRow v p i t x ≤ 0)

/-- The Bayesian LP accepts the mechanism's coordinates exactly when it is BIC and interim IR. -/
theorem bayesFeasible_ofMechanism_iff (v : ∀ i, Θ i → F → ℝ) (p : ((j : ι) → Θ j) → ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1) (m : Mechanism Θ F) :
    BayesFeasible v p (ofMechanism m) ↔
      IsBayesIncentiveCompatible p hp hp1 (fun i b ↦ utility v i (b i)) m ∧ IsInterimIR v p m := by
  simp [BayesFeasible, simplexFeasible_ofMechanism, bicRow, interimIRRow,
    sliceUtilityRow_ofMechanism, IsBayesIncentiveCompatible, IsInterimIR, Function.comp_def]

/-- Every ex-post feasible point is feasible for the Bayesian LP under any joint prior. -/
theorem bayesFeasible_of_exPostFeasible (v : ∀ i, Θ i → F → ℝ)
    (p : ((j : ι) → Θ j) → ℝ) (hp : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1)
    {x : Point Θ F} (hx : ExPostFeasible v x) : BayesFeasible v p x := by
  let m := toMechanism x hx.1
  have hm : ofMechanism m = x := ofMechanism_toMechanism x hx.1
  have hi := (exPostFeasible_ofMechanism_iff v m).mp (hm ▸ hx)
  rw [← hm, bayesFeasible_ofMechanism_iff v p hp hp1]
  refine ⟨isBayesIncentiveCompatible_of_isDominantStrategyIncentiveCompatible hi.1 hp hp1, ?_⟩
  intro i t
  exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (hp b) (hi.2 i b)

/-- The `p`-weighted payment coefficients of the common maximization objective. -/
noncomputable def revenueRow (p : ((j : ι) → Θ j) → ℝ) : Point Θ F →ₗ[ℝ] ℝ :=
  ∑ b, p b • ∑ i, payment b i

/-- The `p`-weighted total payment under truthful reports; this is expected revenue when the
weights are nonnegative and sum to one. -/
noncomputable def expectedRevenue (p : ((j : ι) → Θ j) → ℝ) (m : Mechanism Θ F) : ℝ :=
  ∑ b, p b * ∑ i, (m b).2 i

omit [Fintype F] [∀ i, DecidableEq (Θ i)] in
@[simp] theorem revenueRow_ofMechanism (p : ((j : ι) → Θ j) → ℝ) (m : Mechanism Θ F) :
    (revenueRow p : Point Θ F →ₗ[ℝ] ℝ) (ofMechanism m) = expectedRevenue p m := by
  simp [revenueRow, expectedRevenue, LinearMap.sum_apply, smul_eq_mul, payment, ofMechanism]

omit [∀ i, DecidableEq (Θ i)] in
/-- Both versions of the objective agree on a reconstructed point. -/
@[simp] theorem expectedRevenue_toMechanism (p : ((j : ι) → Θ j) → ℝ)
    (x : Point Θ F) (hx : SimplexFeasible x) :
    expectedRevenue p (toMechanism x hx) = revenueRow p x :=
  (revenueRow_ofMechanism p (toMechanism x hx)).symm.trans
    (congrArg (fun y : Point Θ F ↦ revenueRow p y) (ofMechanism_toMechanism x hx))

omit [∀ i, DecidableEq (Θ i)] in
/-- The ex-post LP and the DSIC, ex-post IR mechanisms attain the same `p`-weighted payment
totals. -/
theorem exists_exPostFeasible_revenue_iff (v : ∀ i, Θ i → F → ℝ)
    (p : ((j : ι) → Θ j) → ℝ) (R : ℝ) :
    (∃ x, ExPostFeasible v x ∧ revenueRow p x = R) ↔
      ∃ m, IsDominantStrategyIncentiveCompatible (utility v) m ∧ IsExPostIR v m ∧
        expectedRevenue p m = R := by
  constructor
  · rintro ⟨x, hx, hR⟩
    let m := toMechanism x hx.1
    have hi := (exPostFeasible_ofMechanism_iff v m).mp (by simpa [m] using hx)
    exact ⟨m, hi.1, hi.2, (expectedRevenue_toMechanism p x hx.1).trans hR⟩
  · rintro ⟨m, hIC, hIR, hR⟩
    exact ⟨ofMechanism m, (exPostFeasible_ofMechanism_iff v m).mpr ⟨hIC, hIR⟩,
      (revenueRow_ofMechanism p m).trans hR⟩

/-- The joint-prior LP and the BIC, interim IR mechanisms attain the same revenues. -/
theorem exists_bayesFeasible_revenue_iff (v : ∀ i, Θ i → F → ℝ)
    (p : ((j : ι) → Θ j) → ℝ) (hp : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1) (R : ℝ) :
    (∃ x, BayesFeasible v p x ∧ revenueRow p x = R) ↔
      ∃ m, IsBayesIncentiveCompatible p hp hp1 (fun i b ↦ utility v i (b i)) m ∧
        IsInterimIR v p m ∧ expectedRevenue p m = R := by
  constructor
  · rintro ⟨x, hx, hR⟩
    let m := toMechanism x hx.1
    have hi := (bayesFeasible_ofMechanism_iff v p hp hp1 m).mp (by simpa [m] using hx)
    exact ⟨m, hi.1, hi.2, (expectedRevenue_toMechanism p x hx.1).trans hR⟩
  · rintro ⟨m, hIC, hIR, hR⟩
    exact ⟨ofMechanism m, (bayesFeasible_ofMechanism_iff v p hp hp1 m).mpr ⟨hIC, hIR⟩,
      (revenueRow_ofMechanism p m).trans hR⟩

/-- Total weight of the profiles in which the bidder has the given type; for a prior, the
marginal mass of that type. -/
noncomputable def sliceMass (p : ((j : ι) → Θ j) → ℝ) (i : ι) (t : Θ i) : ℝ :=
  ∑ b ∈ univ.filter (fun b : (j : ι) → Θ j ↦ b i = t), p b

/-- On the truthful type's slice of total weight `s`, the weight `p b / s`; zero off the slice.
These weights form a probability law when the weights `p` are nonnegative and `s` is positive
(`conditionalWeight_probability`); no conditioning is asserted at a type of zero mass. -/
noncomputable def conditionalWeight (p : ((j : ι) → Θ j) → ℝ) (i : ι) (t : Θ i)
    (b : (j : ι) → Θ j) : ℝ :=
  if b i = t then p b / sliceMass p i t else 0

/-- For nonnegative weights, conditioning on a type of positive slice mass yields a probability
law. -/
theorem conditionalWeight_probability (p : ((j : ι) → Θ j) → ℝ)
    (hp : ∀ b, 0 ≤ p b) (i : ι) (t : Θ i) (hm : 0 < sliceMass p i t) :
    (∀ b, 0 ≤ conditionalWeight p i t b) ∧ ∑ b, conditionalWeight p i t b = 1 := by
  constructor
  · intro b
    unfold conditionalWeight
    split
    · exact div_nonneg (hp b) hm.le
    · exact le_rfl
  · simp only [conditionalWeight, ← Finset.sum_filter, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hm.ne'

omit [Fintype F] in
/-- For positive slice mass, Atlas's unnormalized interim utility equals the slice mass times the
`conditionalWeight`-weighted sum of utilities, for either truthful or deviating report rules
`h`. For nonnegative weights that sum is the conditional expected utility. -/
theorem interimUtility_eq_mass_mul_conditional {O : Type*} (p : ((j : ι) → Θ j) → ℝ)
    (u : ι → ((j : ι) → Θ j) → O → ℝ) (i : ι) (t : Θ i) (hm : 0 < sliceMass p i t)
    (h : ((j : ι) → Θ j) → O) :
    interimUtility p u i t h = sliceMass p i t * ∑ b, conditionalWeight p i t b * u i b (h b) := by
  simp only [interimUtility, conditionalWeight, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_assoc, mul_comm (sliceMass p i t), div_mul_cancel₀ _ hm.ne']

omit [Fintype F] in
private theorem weight_eq_zero_of_sliceMass_eq_zero (p : ((j : ι) → Θ j) → ℝ)
    (hp : ∀ b, 0 ≤ p b) (i : ι) (t : Θ i) (hm : sliceMass p i t = 0)
    (b : (j : ι) → Θ j) (hb : b i = t) : p b = 0 := by
  apply le_antisymm _ (hp b)
  rw [← hm]
  apply Finset.single_le_sum (fun c _ ↦ hp c)
  simp [hb]

omit [Fintype F] in
/-- For nonnegative weights, the unnormalized utility of a type of zero slice mass is zero for
every report rule. -/
theorem interimUtility_eq_zero_of_sliceMass_eq_zero {O : Type*} (p : ((j : ι) → Θ j) → ℝ)
    (hp : ∀ b, 0 ≤ p b) (u : ι → ((j : ι) → Θ j) → O → ℝ) (i : ι) (t : Θ i)
    (hm : sliceMass p i t = 0) (h : ((j : ι) → Θ j) → O) : interimUtility p u i t h = 0 := by
  apply Finset.sum_eq_zero
  intro b hb
  rw [weight_eq_zero_of_sliceMass_eq_zero p hp i t hm b (Finset.mem_filter.mp hb).2, zero_mul]

/-- For nonnegative weights, the BIC and interim-IR rows of a type of zero slice mass vanish, even
at points that fail the simplex rows. -/
theorem bayesRows_eq_zero_of_sliceMass_eq_zero (v : ∀ i, Θ i → F → ℝ)
    (p : ((j : ι) → Θ j) → ℝ) (hp : ∀ b, 0 ≤ p b) (i : ι) (t r : Θ i)
    (hm : sliceMass p i t = 0) : bicRow v p i t r = 0 ∧ interimIRRow v p i t = 0 := by
  have hz (f : ((j : ι) → Θ j) → ((j : ι) → Θ j)) : sliceUtilityRow v p i t f = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    rw [weight_eq_zero_of_sliceMass_eq_zero p hp i t hm b (Finset.mem_filter.mp hb).2, zero_smul]
  simp [bicRow, interimIRRow, hz]

end MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram
