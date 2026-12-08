/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.RationalLPCertificate
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

/-!
# Compiling finite mechanism design to a linear program

Finite private-value agents `i : ι` with finite type sets `Θ i`, finite outcomes `O`, and report
profiles `Profile Θ = ∀ i, Θ i`. A direct randomized rule with signed charges is a pair of raw
functions `Q : Profile Θ → O → K` (outcome weights) and `t : Profile Θ → ι → K` (signed expected
charge paid *by* each agent). Agent `i` of true type `θ` facing reports `r` has risk-neutral utility
`∑ o, v i θ o * Q r o - t r i`; a negative charge is a subsidy to the agent.

The compiler produces a standard-form program `maximize c ⬝ᵥ x` subject to `x ≥ 0` and
`A *ᵥ x ≤ b`, with nonnegative variables indexed by `Col Θ O`: outcome columns `Q r o`, and two
columns `t⁺ r i`, `t⁻ r i` whose difference is the signed charge. The rows are both directions of
row normalization, forbidden outcomes, and, as selected by `Requirements`, every unilateral
dominant-strategy deviation (`Function.update r i θ'`, evaluated at the true type `r i`), ex-post
individual rationality, prior-weighted Bayesian incentive rows and prior-weighted interim
individual rationality rows. Bayesian rows use sums weighted by the joint profile weights.
When these weights are nonnegative, a type of zero marginal mass imposes vacuous interim rows.
All types remain possible reports. For signed weights, a zero sum need not imply a zero row.

Main results, over any linearly ordered field (`ℚ` and `ℝ` in particular):

* `rowCoeff_dotProduct_*` and `objectiveCoeff_dotProduct`: each coefficient row computes its raw
  semantic finite sum on the decoded rule, for every vector, feasible or not.
* `isLPFeasible_iff`: a vector is feasible iff it is nonnegative and decodes to a feasible rule.
* `isLPFeasible_encode`: every feasible rule, with arbitrary signed charges, has a feasible
  encoding by positive and negative parts, decoding back to the same rule and objective.
* `isOptimalRule_decode_of_lp_optimal`: an optimal LP vector decodes to an optimal rule.
* `primal_of_checks`, `objective_le_dual_of_checks`, `optimalRule_of_checks_zero`: an accepted
  exact rational certificate of `RationalLPCertificate.checksLPGap` for the compiled rational
  instance, enumerated by explicit equivalences with `Fin m` and `Fin n`, gives a real feasible
  rule, a dual bound on every real feasible rule, and real optimality at zero gap.

## Source scope and derived extension

The single-agent lottery LPs are Conitzer and Sandholm (ICEC 2003), §5 Theorem 2 (no payments)
and §7 Theorem 5 (with payments). Their setting has no individual-rationality requirement, and
Theorem 5's proof observes that the agent only cares about its expected payment. Their payment
`π` is paid *to* the agent; the signed-charge convention here is `t = -π`.

The multi-agent compiler here is a derived extension, not the statement of either theorem:
its DSIC and Bayesian families, both ex-post and interim IR families, arbitrary joint profile
weights, and split signed-charge variables are explicit modeling and algebraic additions.
Nisan's §9.6 Definition 9.43 defines Bayesian truthful direct revelation in the independent-type
setting (Definitions 9.40–9.42; the independence assumption is reiterated in §9.7.2). The joint
fiber sums here extend that comparison to correlated private types. Nonnegative normalized
weights give a genuine joint prior; signed or unnormalized weights are only linear data. A
positive true-type marginal permits conditioning, while a nonnegative zero marginal makes its
fiber weights vanish without removing that type as a possible false report.

## References

* Vincent Conitzer and Tuomas Sandholm, "Automated Mechanism Design: Complexity Results Stemming
  from the Single-Agent Setting", ICEC 2003, §5 Theorem 2 and §7 Theorem 5; §§2–3 for the model.
* Noam Nisan, "Introduction to Mechanism Design (for Computer Scientists)", Chapter 9 of
  *Algorithmic Game Theory*, Cambridge University Press, 2007, §9.3.2 Definition 9.15 (DSIC),
  §9.6 Definitions 9.40–9.43 (Bayesian truthfulness), and §9.7.2 (independent private values).
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP

open Finset Matrix MathlibExt.Analysis.Convex

universe u v w z

variable {ι : Type u} {Θ : ι → Type v} {O : Type w} {K : Type z}

/-- Report (or type) profiles: one type for each agent. -/
abbrev Profile (Θ : ι → Type v) : Type (max u v) := ∀ i, Θ i

/-- **Finite mechanism-design instance.** `value i θ o` is agent `i`'s value for outcome `o` at
true type `θ`; `outside i θ` is the outside option; `allowed r o` says whether outcome `o` may be
chosen on report profile `r`; `prior r` is the joint prior weight of profile `r` (no
independence, normalization or full support is assumed by the compiler); the designer's linear
objective is `∑ r o, outcomeWeight r o * Q r o + ∑ r i, chargeWeight r i * t r i`. -/
structure Instance (ι : Type u) (Θ : ι → Type v) (O : Type w) (K : Type z) where
  /-- Value of each outcome to each agent at each true type. -/
  value : ∀ i, Θ i → O → K
  /-- Outside option of each agent at each true type. -/
  outside : ∀ i, Θ i → K
  /-- Outcomes the rule may choose on each report profile. -/
  allowed : Profile Θ → O → Bool
  /-- Joint prior weight of each profile. -/
  prior : Profile Θ → K
  /-- Objective coefficient of the outcome weight `Q r o`. -/
  outcomeWeight : Profile Θ → O → K
  /-- Objective coefficient of the charge `t r i`. -/
  chargeWeight : Profile Θ → ι → K

/-- Transport the numerical data of an instance along a ring homomorphism, keeping the allowed
outcomes. -/
def Instance.map {L : Type*} [Semiring K] [Semiring L] (f : K →+* L)
    (I : Instance ι Θ O K) : Instance ι Θ O L where
  value i θ o := f (I.value i θ o)
  outside i θ := f (I.outside i θ)
  allowed := I.allowed
  prior r := f (I.prior r)
  outcomeWeight r o := f (I.outcomeWeight r o)
  chargeWeight r i := f (I.chargeWeight r i)

section MapSimp

variable {L : Type*} [Semiring K] [Semiring L] (f : K →+* L) (I : Instance ι Θ O K)

@[simp] theorem Instance.map_value (i : ι) (θ : Θ i) (o : O) :
    (I.map f).value i θ o = f (I.value i θ o) := rfl

@[simp] theorem Instance.map_outside (i : ι) (θ : Θ i) :
    (I.map f).outside i θ = f (I.outside i θ) := rfl

@[simp] theorem Instance.map_allowed : (I.map f).allowed = I.allowed := rfl

@[simp] theorem Instance.map_prior (r : Profile Θ) : (I.map f).prior r = f (I.prior r) := rfl

@[simp] theorem Instance.map_outcomeWeight (r : Profile Θ) (o : O) :
    (I.map f).outcomeWeight r o = f (I.outcomeWeight r o) := rfl

@[simp] theorem Instance.map_chargeWeight (r : Profile Θ) (i : ι) :
    (I.map f).chargeWeight r i = f (I.chargeWeight r i) := rfl

end MapSimp

/-- Which incentive and participation families the program imposes. Normalization and
forbidden outcomes are always imposed. -/
structure Requirements where
  /-- Dominant-strategy incentive compatibility for every unilateral deviation. -/
  dsic : Bool
  /-- Ex-post individual rationality at every profile. -/
  exPostIR : Bool
  /-- Prior-weighted Bayesian incentive compatibility. -/
  bic : Bool
  /-- Prior-weighted interim individual rationality. -/
  interimIR : Bool

/-- **Variables.** Outcome columns `(r, o)`, then positive and negative charge parts `(r, i)`. -/
abbrev Col (Θ : ι → Type v) (O : Type w) : Type (max u v w) :=
  (Profile Θ × O) ⊕ ((Profile Θ × ι) ⊕ (Profile Θ × ι))

/-- **Constraint rows.** In order: upper normalization `r`, lower normalization `r`, forbidden
outcome `(r, o)`, dominant-strategy deviation `⟨i, r, θ'⟩`, ex-post IR `(i, r)`, Bayesian
deviation `⟨i, θ, θ'⟩`, interim IR `⟨i, θ⟩`. -/
abbrev Row (Θ : ι → Type v) (O : Type w) : Type (max u v w) :=
  Profile Θ ⊕ Profile Θ ⊕ (Profile Θ × O) ⊕ (Σ i, Profile Θ × Θ i) ⊕ (ι × Profile Θ) ⊕
    (Σ i, Θ i × Θ i) ⊕ (Σ i, Θ i)

section Semantics

variable [Fintype O]

/-- Expected utility of agent `i` with true type `θ` when the reported profile is `r`:
`∑ o, value i θ o * Q r o - t r i`. -/
def utility [Ring K] (I : Instance ι Θ O K) (Q : Profile Θ → O → K) (t : Profile Θ → ι → K)
    (i : ι) (θ : Θ i) (r : Profile Θ) : K :=
  ∑ o, I.value i θ o * Q r o - t r i

/-- The designer's linear objective of a rule. -/
def objective [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)] [Ring K] (I : Instance ι Θ O K)
    (Q : Profile Θ → O → K) (t : Profile Θ → ι → K) : K :=
  ∑ r, ∑ o, I.outcomeWeight r o * Q r o + ∑ r, ∑ i, I.chargeWeight r i * t r i

variable [DecidableEq ι] [Ring K] [PartialOrder K]

/-- **Dominant-strategy incentive compatibility.** For every agent, true profile `r` and report
`θ'`, misreporting `θ'` (the unilateral `Function.update r i θ'`) does not raise the agent's
utility at its true type `r i`. -/
def IsDSIC (I : Instance ι Θ O K) (Q : Profile Θ → O → K) (t : Profile Θ → ι → K) : Prop :=
  ∀ (i : ι) (r : Profile Θ) (θ' : Θ i),
    utility I Q t i (r i) (Function.update r i θ') ≤ utility I Q t i (r i) r

/-- **Ex-post individual rationality.** At every profile each agent gets at least its outside
option (in expectation over the rule's lottery). -/
def IsExPostIR (I : Instance ι Θ O K) (Q : Profile Θ → O → K) (t : Profile Θ → ι → K) : Prop :=
  ∀ (i : ι) (r : Profile Θ), I.outside i (r i) ≤ utility I Q t i (r i) r

variable [Fintype ι] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)]

/-- Profiles in which agent `i` has type `θ`. -/
def fiber (i : ι) (θ : Θ i) : Finset (Profile Θ) :=
  univ.filter fun r => r i = θ

/-- **Prior-weighted Bayesian incentive compatibility.** For every agent, true type `θ` and report
`θ'`, the prior-weighted (unnormalized) sum over profiles with `r i = θ` of utility after
misreporting does not exceed that of truthful reporting. -/
def IsBIC (I : Instance ι Θ O K) (Q : Profile Θ → O → K) (t : Profile Θ → ι → K) : Prop :=
  ∀ (i : ι) (θ θ' : Θ i),
    ∑ r ∈ fiber i θ, I.prior r * utility I Q t i θ (Function.update r i θ') ≤
      ∑ r ∈ fiber i θ, I.prior r * utility I Q t i θ r

/-- **Prior-weighted interim individual rationality.** For every agent and type `θ`, the
prior-weighted sum of truthful utilities over profiles with `r i = θ` is at least the
prior-weighted outside option. -/
def IsInterimIR (I : Instance ι Θ O K) (Q : Profile Θ → O → K) (t : Profile Θ → ι → K) : Prop :=
  ∀ (i : ι) (θ : Θ i),
    ∑ r ∈ fiber i θ, I.prior r * I.outside i θ ≤ ∑ r ∈ fiber i θ, I.prior r * utility I Q t i θ r

/-- **Feasible rule.** Outcome weights are nonnegative, sum to one at every report profile and
vanish on forbidden outcomes; the selected incentive and participation families hold. Charges
are arbitrary signed values. -/
structure IsFeasibleRule (req : Requirements) (I : Instance ι Θ O K) (Q : Profile Θ → O → K)
    (t : Profile Θ → ι → K) : Prop where
  nonneg : ∀ r o, 0 ≤ Q r o
  sum_eq_one : ∀ r, ∑ o, Q r o = 1
  forbidden : ∀ r o, I.allowed r o = false → Q r o = 0
  dsic : req.dsic = true → IsDSIC I Q t
  exPostIR : req.exPostIR = true → IsExPostIR I Q t
  bic : req.bic = true → IsBIC I Q t
  interimIR : req.interimIR = true → IsInterimIR I Q t

end Semantics

section Encoding

/-- Outcome weights read from a variable vector. -/
def decodeQ [Ring K] (x : Col Θ O → K) : Profile Θ → O → K :=
  fun r o => x (.inl (r, o))

/-- Signed charges read from a variable vector: positive part minus negative part. -/
def decodeT [Ring K] (x : Col Θ O → K) : Profile Θ → ι → K :=
  fun r i => x (.inr (.inl (r, i))) - x (.inr (.inr (r, i)))

/-- **Encoding** of a rule with signed charges, splitting each charge into its positive and
negative parts. -/
def encode [Ring K] [LinearOrder K] (Q : Profile Θ → O → K) (t : Profile Θ → ι → K) : Col Θ O → K
  | .inl p => Q p.1 p.2
  | .inr (.inl p) => max (t p.1 p.2) 0
  | .inr (.inr p) => max (-t p.1 p.2) 0

variable [Ring K] [LinearOrder K] [IsOrderedRing K]

omit [IsOrderedRing K] in
@[simp] theorem decodeQ_encode (Q : Profile Θ → O → K) (t : Profile Θ → ι → K) :
    decodeQ (encode Q t) = Q :=
  rfl

@[simp] theorem decodeT_encode (Q : Profile Θ → O → K) (t : Profile Θ → ι → K) :
    decodeT (encode Q t) = t := by
  funext r i
  exact max_zero_sub_max_neg_zero_eq_self (t r i)

omit [IsOrderedRing K] in
theorem encode_nonneg_iff (Q : Profile Θ → O → K) (t : Profile Θ → ι → K) :
    (∀ c, 0 ≤ encode Q t c) ↔ ∀ r o, 0 ≤ Q r o := by
  constructor
  · intro h r o
    exact h (.inl (r, o))
  · intro h c
    rcases c with p | p | p
    · exact h p.1 p.2
    · exact le_max_right _ _
    · exact le_max_right _ _

end Encoding

section Compiler

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [Fintype O]
  [DecidableEq O] [Ring K]


/-- Coefficients of the linear form `x ↦ decodeQ x r o`. -/
def qCoeff (r : Profile Θ) (o : O) : Col Θ O → K
  | .inl p => if p = (r, o) then 1 else 0
  | .inr _ => 0

/-- Coefficients of the linear form `x ↦ ∑ o, decodeQ x r o`. -/
def massCoeff (r : Profile Θ) : Col Θ O → K
  | .inl p => if p.1 = r then 1 else 0
  | .inr _ => 0

/-- Coefficients of the linear form `x ↦ utility I (decodeQ x) (decodeT x) i θ r`. -/
def utilityCoeff (I : Instance ι Θ O K) (i : ι) (θ : Θ i) (r : Profile Θ) : Col Θ O → K
  | .inl p => if p.1 = r then I.value i θ p.2 else 0
  | .inr (.inl p) => if p = (r, i) then -1 else 0
  | .inr (.inr p) => if p = (r, i) then 1 else 0

/-- **Objective vector.** -/
def objectiveCoeff (I : Instance ι Θ O K) : Col Θ O → K
  | .inl p => I.outcomeWeight p.1 p.2
  | .inr (.inl p) => I.chargeWeight p.1 p.2
  | .inr (.inr p) => -I.chargeWeight p.1 p.2

/-- **Constraint coefficients**, one row of `A` per `Row`. Unselected families are zero rows. -/
def rowCoeff (req : Requirements) (I : Instance ι Θ O K) : Row Θ O → Col Θ O → K
  | .inl r => massCoeff r
  | .inr (.inl r) => -massCoeff r
  | .inr (.inr (.inl (r, o))) => if I.allowed r o then 0 else qCoeff r o
  | .inr (.inr (.inr (.inl ⟨i, r, θ'⟩))) =>
      if req.dsic then
        utilityCoeff I i (r i) (Function.update r i θ') - utilityCoeff I i (r i) r
      else 0
  | .inr (.inr (.inr (.inr (.inl (i, r))))) =>
      if req.exPostIR then -utilityCoeff I i (r i) r else 0
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨i, θ, θ'⟩))))) =>
      if req.bic then
        ∑ r ∈ fiber i θ,
          I.prior r • (utilityCoeff I i θ (Function.update r i θ') - utilityCoeff I i θ r)
      else 0
  | .inr (.inr (.inr (.inr (.inr (.inr ⟨i, θ⟩))))) =>
      if req.interimIR then -∑ r ∈ fiber i θ, I.prior r • utilityCoeff I i θ r else 0

/-- **Constraint matrix** `A` of the compiled program. -/
def matrix (req : Requirements) (I : Instance ι Θ O K) : Matrix (Row Θ O) (Col Θ O) K :=
  Matrix.of (rowCoeff req I)

/-- **Right-hand side** `b` of the compiled program. -/
def rhs (req : Requirements) (I : Instance ι Θ O K) : Row Θ O → K
  | .inl _ => 1
  | .inr (.inl _) => -1
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl _))) => 0
  | .inr (.inr (.inr (.inr (.inl (i, r))))) => if req.exPostIR then -I.outside i (r i) else 0
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 0
  | .inr (.inr (.inr (.inr (.inr (.inr ⟨i, θ⟩))))) =>
      if req.interimIR then -∑ r ∈ fiber i θ, I.prior r * I.outside i θ else 0


/-- Feasibility in the compiled program: `x ≥ 0` and `A *ᵥ x ≤ b`. -/
def IsLPFeasible [PartialOrder K] (req : Requirements) (I : Instance ι Θ O K)
    (x : Col Θ O → K) : Prop :=
  (∀ c, 0 ≤ x c) ∧ ∀ j, (matrix req I *ᵥ x) j ≤ rhs req I j

/-- Feasibility of an explicit vector is decided by finitely many exact comparisons. -/
instance [PartialOrder K] [DecidableLE K] (req : Requirements) (I : Instance ι Θ O K)
    (x : Col Θ O → K) : Decidable (IsLPFeasible req I x) :=
  inferInstanceAs (Decidable ((∀ c, 0 ≤ x c) ∧ ∀ j, (matrix req I *ᵥ x) j ≤ rhs req I j))

/-! ### Dot products of coefficient rows -/

theorem qCoeff_dotProduct (r : Profile Θ) (o : O) (x : Col Θ O → K) :
    qCoeff r o ⬝ᵥ x = decodeQ x r o := by
  simp [dotProduct, qCoeff, decodeQ, Fintype.sum_sum_type]

omit [DecidableEq O] in
theorem massCoeff_dotProduct (r : Profile Θ) (x : Col Θ O → K) :
    massCoeff r ⬝ᵥ x = ∑ o, decodeQ x r o := by
  simp only [dotProduct, Fintype.sum_sum_type, massCoeff, decodeQ, ite_mul, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)]
  simp

omit [DecidableEq O] in
theorem utilityCoeff_dotProduct (I : Instance ι Θ O K) (i : ι) (θ : Θ i) (r : Profile Θ)
    (x : Col Θ O → K) :
    utilityCoeff I i θ r ⬝ᵥ x = utility I (decodeQ x) (decodeT x) i θ r := by
  simp only [dotProduct, Fintype.sum_sum_type, utilityCoeff, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, utility, decodeQ, decodeT,
    Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero, neg_one_mul, one_mul]
  abel

omit [∀ i, DecidableEq (Θ i)] [DecidableEq O] in
/-- For every vector, feasible or not, the coefficient dot product equals the decoded rule's
objective; it depends on the signed charge, not on its noncanonical split. -/
theorem objectiveCoeff_dotProduct (I : Instance ι Θ O K) (x : Col Θ O → K) :
    objectiveCoeff I ⬝ᵥ x = objective I (decodeQ x) (decodeT x) := by
  simp only [dotProduct, Fintype.sum_sum_type, objectiveCoeff, objective, decodeQ, decodeT,
    Fintype.sum_prod_type, mul_sub, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  abel

/-- Row `r` of `A *ᵥ x` is the dot product of the coefficient row with `x`. -/
theorem matrix_mulVec_apply (req : Requirements) (I : Instance ι Θ O K) (x : Col Θ O → K)
    (j : Row Θ O) : (matrix req I *ᵥ x) j = rowCoeff req I j ⬝ᵥ x :=
  rfl

/-! ### Each row computes its semantic inequality -/

theorem rowCoeff_dotProduct_normUpper (req : Requirements) (I : Instance ι Θ O K)
    (x : Col Θ O → K) (r : Profile Θ) :
    rowCoeff req I (.inl r) ⬝ᵥ x = ∑ o, decodeQ x r o :=
  massCoeff_dotProduct r x

theorem rowCoeff_dotProduct_normLower (req : Requirements) (I : Instance ι Θ O K)
    (x : Col Θ O → K) (r : Profile Θ) :
    rowCoeff req I (.inr (.inl r)) ⬝ᵥ x = -∑ o, decodeQ x r o := by
  simp [rowCoeff, neg_dotProduct, massCoeff_dotProduct]

theorem rowCoeff_dotProduct_forbidden (req : Requirements) (I : Instance ι Θ O K)
    (x : Col Θ O → K) (r : Profile Θ) (o : O) :
    rowCoeff req I (.inr (.inr (.inl (r, o)))) ⬝ᵥ x =
      if I.allowed r o then 0 else decodeQ x r o := by
  by_cases h : I.allowed r o <;> simp [rowCoeff, h, qCoeff_dotProduct]

theorem rowCoeff_dotProduct_dsic (req : Requirements) (I : Instance ι Θ O K)
    (x : Col Θ O → K) (i : ι) (r : Profile Θ) (θ' : Θ i) :
    rowCoeff req I (.inr (.inr (.inr (.inl ⟨i, r, θ'⟩)))) ⬝ᵥ x =
      if req.dsic then
        utility I (decodeQ x) (decodeT x) i (r i) (Function.update r i θ') -
          utility I (decodeQ x) (decodeT x) i (r i) r
      else 0 := by
  by_cases h : req.dsic <;> simp [rowCoeff, h, sub_dotProduct, utilityCoeff_dotProduct]

theorem rowCoeff_dotProduct_exPostIR (req : Requirements) (I : Instance ι Θ O K)
    (x : Col Θ O → K) (i : ι) (r : Profile Θ) :
    rowCoeff req I (.inr (.inr (.inr (.inr (.inl (i, r)))))) ⬝ᵥ x =
      if req.exPostIR then -utility I (decodeQ x) (decodeT x) i (r i) r else 0 := by
  by_cases h : req.exPostIR <;> simp [rowCoeff, h, neg_dotProduct, utilityCoeff_dotProduct]

theorem rowCoeff_dotProduct_bic (req : Requirements) (I : Instance ι Θ O K)
    (x : Col Θ O → K) (i : ι) (θ θ' : Θ i) :
    rowCoeff req I (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, θ, θ'⟩)))))) ⬝ᵥ x =
      if req.bic then
        ∑ r ∈ fiber i θ, I.prior r *
          (utility I (decodeQ x) (decodeT x) i θ (Function.update r i θ') -
            utility I (decodeQ x) (decodeT x) i θ r)
      else 0 := by
  by_cases h : req.bic <;>
    simp [rowCoeff, h, sum_dotProduct, smul_dotProduct, sub_dotProduct,
      utilityCoeff_dotProduct]

theorem rowCoeff_dotProduct_interimIR (req : Requirements) (I : Instance ι Θ O K)
    (x : Col Θ O → K) (i : ι) (θ : Θ i) :
    rowCoeff req I (.inr (.inr (.inr (.inr (.inr (.inr ⟨i, θ⟩)))))) ⬝ᵥ x =
      if req.interimIR then
        -∑ r ∈ fiber i θ, I.prior r * utility I (decodeQ x) (decodeT x) i θ r
      else 0 := by
  by_cases h : req.interimIR <;>
    simp [rowCoeff, h, neg_dotProduct, sum_dotProduct, smul_dotProduct,
      utilityCoeff_dotProduct]

/-! ### Encoding and decoding -/

section Order

variable [LinearOrder K] [IsOrderedRing K]


omit [∀ i, DecidableEq (Θ i)] [DecidableEq O] in
theorem objective_encode (I : Instance ι Θ O K) (Q : Profile Θ → O → K)
    (t : Profile Θ → ι → K) : objectiveCoeff I ⬝ᵥ encode Q t = objective I Q t := by
  rw [objectiveCoeff_dotProduct, decodeQ_encode, decodeT_encode]

/-- **Row semantics.** For a nonnegative vector, the compiled rows hold iff the decoded raw rule
is feasible. -/
theorem isLPFeasible_iff (req : Requirements) (I : Instance ι Θ O K) (x : Col Θ O → K) :
    IsLPFeasible req I x ↔ (∀ c, 0 ≤ x c) ∧ IsFeasibleRule req I (decodeQ x) (decodeT x) := by
  unfold IsLPFeasible
  refine and_congr_right fun hx => ?_
  have hQ : ∀ r o, 0 ≤ decodeQ x r o := fun r o => hx (.inl (r, o))
  simp only [matrix_mulVec_apply, Sum.forall, Sigma.forall, Prod.forall,
    rowCoeff_dotProduct_normUpper, rowCoeff_dotProduct_normLower,
    rowCoeff_dotProduct_forbidden, rowCoeff_dotProduct_dsic, rowCoeff_dotProduct_exPostIR,
    rowCoeff_dotProduct_bic, rowCoeff_dotProduct_interimIR, rhs]
  constructor
  · rintro ⟨hU, hL, hF, hD, hE, hB, hI⟩
    refine ⟨hQ, fun r => le_antisymm (hU r) (by simpa using hL r), ?_, ?_, ?_, ?_, ?_⟩
    · intro r o ho
      have := hF r o
      simp only [ho, Bool.false_eq_true, ite_false] at this
      exact le_antisymm this (hQ r o)
    · intro h i r θ'
      have := hD i r θ'
      simp only [h, ite_true] at this
      exact sub_nonpos.mp this
    · intro h i r
      have := hE i r
      simp only [h, ite_true] at this
      exact neg_le_neg_iff.mp this
    · intro h i θ θ'
      have := hB i θ θ'
      simp only [h, ite_true, mul_sub, Finset.sum_sub_distrib] at this
      exact sub_nonpos.mp this
    · intro h i θ
      have := hI i θ
      simp only [h, ite_true] at this
      exact neg_le_neg_iff.mp this
  · intro hR
    refine ⟨fun r => (hR.sum_eq_one r).le, fun r => by simp [hR.sum_eq_one r], ?_, ?_, ?_, ?_,
      ?_⟩
    · intro r o
      cases ho : I.allowed r o
      · simp [hR.forbidden r o ho]
      · simp
    · intro i r θ'
      cases h : req.dsic
      · simp
      · simpa using sub_nonpos.mpr (hR.dsic h i r θ')
    · intro i r
      cases h : req.exPostIR
      · simp
      · simpa using hR.exPostIR h i r
    · intro i θ θ'
      cases h : req.bic
      · simp
      · simp only [ite_true, mul_sub, Finset.sum_sub_distrib]
        exact sub_nonpos.mpr (hR.bic h i θ θ')
    · intro i θ
      cases h : req.interimIR
      · simp
      · simpa using hR.interimIR h i θ

/-- **Soundness (decoding).** Every feasible vector, with arbitrary nonnegative charge parts,
decodes to a feasible rule with the same objective. -/
theorem isFeasibleRule_decode {req : Requirements} {I : Instance ι Θ O K} {x : Col Θ O → K}
    (hx : IsLPFeasible req I x) :
    IsFeasibleRule req I (decodeQ x) (decodeT x) ∧
      objectiveCoeff I ⬝ᵥ x = objective I (decodeQ x) (decodeT x) :=
  ⟨((isLPFeasible_iff req I x).mp hx).2, objectiveCoeff_dotProduct I x⟩

/-- **Completeness (encoding).** Every feasible rule, with arbitrary signed charges, encodes to a
feasible vector that decodes back to the same rule and has the same objective. -/
theorem isLPFeasible_encode {req : Requirements} {I : Instance ι Θ O K}
    {Q : Profile Θ → O → K} {t : Profile Θ → ι → K} (h : IsFeasibleRule req I Q t) :
    IsLPFeasible req I (encode Q t) ∧ decodeQ (encode Q t) = Q ∧ decodeT (encode Q t) = t ∧
      objectiveCoeff I ⬝ᵥ encode Q t = objective I Q t := by
  refine ⟨?_, decodeQ_encode Q t, decodeT_encode Q t, objective_encode I Q t⟩
  rw [isLPFeasible_iff, decodeQ_encode, decodeT_encode]
  exact ⟨(encode_nonneg_iff Q t).mpr h.nonneg, h⟩

/-- A rule is optimal when it is feasible and no feasible rule has a larger objective. -/
def IsOptimalRule (req : Requirements) (I : Instance ι Θ O K) (Q : Profile Θ → O → K)
    (t : Profile Θ → ι → K) : Prop :=
  IsFeasibleRule req I Q t ∧
    ∀ Q' t', IsFeasibleRule req I Q' t' → objective I Q' t' ≤ objective I Q t

/-- **Optimality transfer.** An optimal vector of the compiled program decodes to an optimal
rule among all feasible rules over `K`. -/
theorem isOptimalRule_decode_of_lp_optimal {req : Requirements} {I : Instance ι Θ O K}
    {x : Col Θ O → K} (hx : IsLPFeasible req I x)
    (hopt : ∀ x', IsLPFeasible req I x' → objectiveCoeff I ⬝ᵥ x' ≤ objectiveCoeff I ⬝ᵥ x) :
    IsOptimalRule req I (decodeQ x) (decodeT x) := by
  refine ⟨(isFeasibleRule_decode hx).1, fun Q' t' h' => ?_⟩
  obtain ⟨hf, -, -, hobj⟩ := isLPFeasible_encode h'
  rw [← hobj, ← objectiveCoeff_dotProduct]
  exact hopt _ hf

/-- **Optimality transfer, converse.** The encoding of an optimal rule is an optimal vector. -/
theorem lp_optimal_encode_of_isOptimalRule {req : Requirements} {I : Instance ι Θ O K}
    {Q : Profile Θ → O → K} {t : Profile Θ → ι → K} (h : IsOptimalRule req I Q t) :
    IsLPFeasible req I (encode Q t) ∧
      ∀ x', IsLPFeasible req I x' → objectiveCoeff I ⬝ᵥ x' ≤ objectiveCoeff I ⬝ᵥ encode Q t := by
  refine ⟨(isLPFeasible_encode h.1).1, fun x' hx' => ?_⟩
  rw [objective_encode, objectiveCoeff_dotProduct]
  exact h.2 _ _ (isFeasibleRule_decode hx').1

end Order


end Compiler

/-! ### Prior-weighted rows: positive and zero marginal mass -/

section Bayes

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [Fintype O]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- On a type of positive marginal mass the prior-weighted Bayesian row is equivalent to the
conditional (normalized) comparison. -/
theorem bic_row_iff_conditional (I : Instance ι Θ O K) (Q : Profile Θ → O → K)
    (t : Profile Θ → ι → K) (i : ι) (θ θ' : Θ i)
    (hm : 0 < ∑ r ∈ fiber i θ, I.prior r) :
    (∑ r ∈ fiber i θ, I.prior r * utility I Q t i θ (Function.update r i θ') ≤
        ∑ r ∈ fiber i θ, I.prior r * utility I Q t i θ r) ↔
      (∑ r ∈ fiber i θ, I.prior r * utility I Q t i θ (Function.update r i θ')) /
          ∑ r ∈ fiber i θ, I.prior r ≤
        (∑ r ∈ fiber i θ, I.prior r * utility I Q t i θ r) / ∑ r ∈ fiber i θ, I.prior r :=
  (div_le_div_iff_of_pos_right hm).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A type whose profiles all have zero prior weight imposes no Bayesian or interim row: both
sides are exactly zero. -/
theorem bic_row_of_null_fiber (I : Instance ι Θ O K) (Q : Profile Θ → O → K)
    (t : Profile Θ → ι → K) (i : ι) (θ θ' : Θ i)
    (h0 : ∀ r ∈ fiber i θ, I.prior r = 0) :
    ∑ r ∈ fiber i θ, I.prior r * utility I Q t i θ (Function.update r i θ') = 0 ∧
      ∑ r ∈ fiber i θ, I.prior r * utility I Q t i θ r = 0 ∧
      ∑ r ∈ fiber i θ, I.prior r * I.outside i θ = 0 :=
  ⟨Finset.sum_eq_zero fun r hr => by simp [h0 r hr],
    Finset.sum_eq_zero fun r hr => by simp [h0 r hr],
    Finset.sum_eq_zero fun r hr => by simp [h0 r hr]⟩

omit [Fintype O] in
/-- Nonnegative joint weights with zero true-type marginal vanish at every profile in that
fiber. No type or possible report is removed. -/
theorem prior_eq_zero_of_zero_marginal (I : Instance ι Θ O K) (i : ι) (θ : Θ i)
    (hprior : ∀ r, 0 ≤ I.prior r) (hm : ∑ r ∈ fiber i θ, I.prior r = 0) :
    ∀ r ∈ fiber i θ, I.prior r = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hprior r)).mp hm

/-- A nonnegative zero marginal makes every Bayesian deviation comparison and the interim
participation comparison of that true type exactly zero, for arbitrary rules and false reports. -/
theorem bic_row_of_zero_marginal (I : Instance ι Θ O K) (Q : Profile Θ → O → K)
    (t : Profile Θ → ι → K) (i : ι) (θ θ' : Θ i)
    (hprior : ∀ r, 0 ≤ I.prior r) (hm : ∑ r ∈ fiber i θ, I.prior r = 0) :
    ∑ r ∈ fiber i θ, I.prior r * utility I Q t i θ (Function.update r i θ') = 0 ∧
      ∑ r ∈ fiber i θ, I.prior r * utility I Q t i θ r = 0 ∧
      ∑ r ∈ fiber i θ, I.prior r * I.outside i θ = 0 :=
  bic_row_of_null_fiber I Q t i θ θ' (prior_eq_zero_of_zero_marginal I i θ hprior hm)

omit [Fintype O] in
/-- Every compiled Bayesian row for a nonnegative zero-marginal true type is the zero vector.
False reports are still quantified over the entire declared type set. -/
theorem rowCoeff_bic_of_zero_marginal [DecidableEq O] (req : Requirements)
    (I : Instance ι Θ O K) (i : ι) (θ θ' : Θ i)
    (hprior : ∀ r, 0 ≤ I.prior r) (hm : ∑ r ∈ fiber i θ, I.prior r = 0) :
    rowCoeff req I (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, θ, θ'⟩)))))) = 0 := by
  have h0 := prior_eq_zero_of_zero_marginal I i θ hprior hm
  simp only [rowCoeff]
  split_ifs
  · exact Finset.sum_eq_zero fun r hr => by rw [h0 r hr, zero_smul]
  · rfl

end Bayes

/-! ### Scalar transport -/

section Map

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [Fintype O]
  [DecidableEq O] {L : Type*} [Ring K] [Ring L]

omit [Fintype O] in
theorem rowCoeff_map (f : K →+* L) (req : Requirements) (I : Instance ι Θ O K)
    (j : Row Θ O) (c : Col Θ O) : rowCoeff req (I.map f) j c = f (rowCoeff req I j c) := by
  have hq : ∀ (r : Profile Θ) (o : O) (c : Col Θ O),
      (qCoeff r o c : L) = f (qCoeff r o c) := by
    intro r o c; rcases c with p | p <;> simp [qCoeff, apply_ite f]
  have hm : ∀ (r : Profile Θ) (c : Col Θ O), (massCoeff r c : L) = f (massCoeff r c) := by
    intro r c; rcases c with p | p <;> simp [massCoeff, apply_ite f]
  have hu : ∀ (i : ι) (θ : Θ i) (r : Profile Θ) (c : Col Θ O),
      utilityCoeff (I.map f) i θ r c = f (utilityCoeff I i θ r c) := by
    intro i θ r c; rcases c with p | p | p <;> simp [utilityCoeff, apply_ite f]
  rcases j with r | r | ⟨r, o⟩ | ⟨i, r, θ'⟩ | ⟨i, r⟩ | ⟨i, θ, θ'⟩ | ⟨i, θ⟩
  · exact hm r c
  · simp [rowCoeff, hm]
  · by_cases h : I.allowed r o <;> simp [rowCoeff, h, hq]
  · by_cases h : req.dsic <;> simp [rowCoeff, h, hu]
  · by_cases h : req.exPostIR <;> simp [rowCoeff, h, hu]
  · by_cases h : req.bic <;> simp [rowCoeff, h, hu, Finset.sum_apply, map_sum]
  · by_cases h : req.interimIR <;>
      simp [rowCoeff, h, hu, Finset.sum_apply, map_sum]

omit [Fintype O] in
theorem matrix_map (f : K →+* L) (req : Requirements) (I : Instance ι Θ O K) :
    matrix req (I.map f) = (matrix req I).map f := by
  ext j c
  exact rowCoeff_map f req I j c

omit [Fintype O] [DecidableEq O] in
theorem rhs_map (f : K →+* L) (req : Requirements) (I : Instance ι Θ O K) (j : Row Θ O) :
    rhs req (I.map f) j = f (rhs req I j) := by
  rcases j with r | r | ⟨r, o⟩ | ⟨i, r, θ'⟩ | ⟨i, r⟩ | ⟨i, θ, θ'⟩ | ⟨i, θ⟩ <;>
    simp [rhs, apply_ite f, map_sum]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [Fintype O]
  [DecidableEq O] in
theorem objectiveCoeff_map (f : K →+* L) (I : Instance ι Θ O K) (c : Col Θ O) :
    objectiveCoeff (I.map f) c = f (objectiveCoeff I c) := by
  rcases c with p | p | p <;> simp [objectiveCoeff]

end Map

/-! ### Finite enumeration and the exact rational checker -/

section Enumeration

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [Fintype O]
  [DecidableEq O] {m n : ℕ}

/-- The compiled constraint matrix, enumerated by `eR : Row Θ O ≃ Fin m`, `eC : Col Θ O ≃ Fin n`. -/
def finMatrix [Ring K] (req : Requirements) (I : Instance ι Θ O K) (eR : Row Θ O ≃ Fin m)
    (eC : Col Θ O ≃ Fin n) : Matrix (Fin m) (Fin n) K :=
  Matrix.reindex eR eC (matrix req I)

/-- The compiled right-hand side, enumerated by `eR`. -/
def finRhs [Ring K] (req : Requirements) (I : Instance ι Θ O K) (eR : Row Θ O ≃ Fin m) :
    Fin m → K :=
  fun j => rhs req I (eR.symm j)

/-- The compiled objective, enumerated by `eC`. -/
def finObjective [Ring K] (I : Instance ι Θ O K) (eC : Col Θ O ≃ Fin n) : Fin n → K :=
  fun k => objectiveCoeff I (eC.symm k)

theorem finMatrix_mulVec [Ring K] (req : Requirements) (I : Instance ι Θ O K)
    (eR : Row Θ O ≃ Fin m) (eC : Col Θ O ≃ Fin n) (x : Fin n → K) (j : Fin m) :
    (finMatrix req I eR eC *ᵥ x) j = (matrix req I *ᵥ (x ∘ eC)) (eR.symm j) := by
  rw [finMatrix, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
  rfl

omit [∀ i, DecidableEq (Θ i)] [DecidableEq O] in
theorem finObjective_dotProduct [Ring K] (I : Instance ι Θ O K) (eC : Col Θ O ≃ Fin n)
    (x : Fin n → K) : finObjective I eC ⬝ᵥ x = objectiveCoeff I ⬝ᵥ (x ∘ eC) := by
  rw [← comp_equiv_dotProduct_comp_equiv (finObjective I eC) x eC]
  congr 1
  funext c
  simp [finObjective]

/-- Feasibility of the enumerated program is feasibility of the compiled program. -/
theorem finFeasible_iff [Ring K] [PartialOrder K] (req : Requirements) (I : Instance ι Θ O K)
    (eR : Row Θ O ≃ Fin m) (eC : Col Θ O ≃ Fin n) (x : Fin n → K) :
    ((∀ k, 0 ≤ x k) ∧ ∀ j, (finMatrix req I eR eC *ᵥ x) j ≤ finRhs req I eR j) ↔
      IsLPFeasible req I (x ∘ eC) := by
  unfold IsLPFeasible
  simp only [finMatrix_mulVec, finRhs, Function.comp_apply]
  exact and_congr ⟨fun h c => h (eC c), fun h k => by simpa using h (eC.symm k)⟩
    ⟨fun h j => by simpa using h (eR j), fun h j => h (eR.symm j)⟩

/-- Real points read from a rational checker vector, as functions of columns. -/
def realPoint (eC : Col Θ O ≃ Fin n) (x : Fin n → ℚ) : Col Θ O → ℝ :=
  fun c => (x (eC c) : ℝ)

omit [Fintype O] in
theorem finMatrix_cast (req : Requirements) (I : Instance ι Θ O ℚ) (eR : Row Θ O ≃ Fin m)
    (eC : Col Θ O ≃ Fin n) :
    Matrix.map (finMatrix req I eR eC) (fun q : ℚ => (q : ℝ)) =
      finMatrix req (I.map (Rat.castHom ℝ)) eR eC := by
  ext j k
  simp [finMatrix, Matrix.reindex_apply, matrix_map]

omit [Fintype O] [DecidableEq O] in
theorem finRhs_cast (req : Requirements) (I : Instance ι Θ O ℚ) (eR : Row Θ O ≃ Fin m)
    (j : Fin m) : ((finRhs req I eR j : ℚ) : ℝ) = finRhs req (I.map (Rat.castHom ℝ)) eR j := by
  simp [finRhs, rhs_map]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [Fintype O]
  [DecidableEq O] in
theorem finObjective_cast (I : Instance ι Θ O ℚ) (eC : Col Θ O ≃ Fin n) (k : Fin n) :
    ((finObjective I eC k : ℚ) : ℝ) = finObjective (I.map (Rat.castHom ℝ)) eC k := by
  simp [finObjective, objectiveCoeff_map]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [Fintype O]
  [DecidableEq O] in
theorem finObjective_dotProduct_cast (I : Instance ι Θ O ℚ) (eC : Col Θ O ≃ Fin n)
    (x : Fin n → ℚ) :
    ((finObjective I eC ⬝ᵥ x : ℚ) : ℝ) =
      finObjective (I.map (Rat.castHom ℝ)) eC ⬝ᵥ fun k => (x k : ℝ) := by
  have h := RingHom.map_dotProduct (Rat.castHom ℝ) (finObjective I eC) x
  rw [Rat.coe_castHom] at h
  rw [h]
  congr 1
  funext k
  exact finObjective_cast I eC k

omit [Fintype O] [DecidableEq O] in
theorem finRhs_dotProduct_cast (req : Requirements) (I : Instance ι Θ O ℚ)
    (eR : Row Θ O ≃ Fin m) (y : Fin m → ℚ) :
    ((finRhs req I eR ⬝ᵥ y : ℚ) : ℝ) =
      finRhs req (I.map (Rat.castHom ℝ)) eR ⬝ᵥ fun j => (y j : ℝ) := by
  have h := RingHom.map_dotProduct (Rat.castHom ℝ) (finRhs req I eR) y
  rw [Rat.coe_castHom] at h
  rw [h]
  congr 1
  funext k
  exact finRhs_cast req I eR k

variable (req : Requirements) (I : Instance ι Θ O ℚ) (eR : Row Θ O ≃ Fin m)
  (eC : Col Θ O ≃ Fin n) (x : Fin n → ℚ) (y : Fin m → ℚ)

/-- **Primal acceptance.** If the exact rational checker accepts `x` (with any dual `y` and any
gap budget), then `x` decodes to a feasible rule of the real instance whose objective is the
rational primal value. -/
theorem primal_of_checks (ε : ℚ)
    (h : RationalLPCertificate.checksLPGap m n (finMatrix req I eR eC) (finRhs req I eR)
      (finObjective I eC) x y ε = true) :
    IsFeasibleRule req (I.map (Rat.castHom ℝ)) (decodeQ (realPoint eC x))
        (decodeT (realPoint eC x)) ∧
      objective (I.map (Rat.castHom ℝ)) (decodeQ (realPoint eC x)) (decodeT (realPoint eC x)) =
        ((finObjective I eC ⬝ᵥ x : ℚ) : ℝ) := by
  obtain ⟨⟨hx0, hAx⟩, -, -, -⟩ :=
    RationalLPCertificate.real_feasible_and_gap_le_of_checks m n _ _ _ x y ε h
  rw [finMatrix_cast] at hAx
  simp only [finRhs_cast] at hAx
  have hfeas : IsLPFeasible req (I.map (Rat.castHom ℝ)) (realPoint eC x) :=
    (finFeasible_iff req (I.map (Rat.castHom ℝ)) eR eC (fun k => (x k : ℝ))).mp ⟨hx0, hAx⟩
  refine ⟨(isFeasibleRule_decode hfeas).1, ?_⟩
  rw [← objectiveCoeff_dotProduct, finObjective_dotProduct_cast, finObjective_dotProduct]
  rfl

/-- **Dual upper bound.** If the exact rational checker accepts the pair (any gap budget), every
real feasible rule of the real instance, with arbitrary real outcome weights and signed real
charges, has objective at most the rational dual value `b ⬝ᵥ y`. -/
theorem objective_le_dual_of_checks (ε : ℚ)
    (h : RationalLPCertificate.checksLPGap m n (finMatrix req I eR eC) (finRhs req I eR)
      (finObjective I eC) x y ε = true)
    (Q : Profile Θ → O → ℝ) (t : Profile Θ → ι → ℝ)
    (hQt : IsFeasibleRule req (I.map (Rat.castHom ℝ)) Q t) :
    objective (I.map (Rat.castHom ℝ)) Q t ≤ ((finRhs req I eR ⬝ᵥ y : ℚ) : ℝ) := by
  obtain ⟨-, ⟨hy0, hAty⟩, -, -⟩ :=
    RationalLPCertificate.real_feasible_and_gap_le_of_checks m n _ _ _ x y ε h
  rw [finMatrix_cast] at hAty
  simp only [finObjective_cast] at hAty
  obtain ⟨hf, -, -, hobj⟩ := isLPFeasible_encode hQt
  set x' : Fin n → ℝ := encode Q t ∘ eC.symm
  have hx' : IsLPFeasible req (I.map (Rat.castHom ℝ)) (x' ∘ eC) := by
    simpa [x', Function.comp_assoc] using hf
  obtain ⟨hx0, hAx⟩ := (finFeasible_iff req (I.map (Rat.castHom ℝ)) eR eC x').mpr hx'
  have hwd := MathlibExt.Analysis.Convex.LPWeakDuality.weak_linear_programming_duality
    (finMatrix req (I.map (Rat.castHom ℝ)) eR eC) (finRhs req (I.map (Rat.castHom ℝ)) eR)
    (finObjective (I.map (Rat.castHom ℝ)) eC) hx0 hAx hy0 hAty
  rw [finObjective_dotProduct] at hwd
  have hc : x' ∘ eC = encode Q t := by simp [x', Function.comp_assoc]
  rw [hc, hobj] at hwd
  rwa [finRhs_dotProduct_cast]

/-- **Zero-gap optimality.** If the exact rational checker accepts the pair at zero gap, the
decoded rule of `x` is a feasible rule of the real instance and its objective is at least that
of every real feasible rule (arbitrary real outcome weights and signed real charges, not only
rational ones); the rational primal and dual values coincide. -/
theorem optimalRule_of_checks_zero
    (h : RationalLPCertificate.checksLPGap m n (finMatrix req I eR eC) (finRhs req I eR)
      (finObjective I eC) x y 0 = true) :
    IsOptimalRule req (I.map (Rat.castHom ℝ)) (decodeQ (realPoint eC x))
        (decodeT (realPoint eC x)) ∧
      finObjective I eC ⬝ᵥ x = finRhs req I eR ⬝ᵥ y := by
  obtain ⟨hR, hobj⟩ := primal_of_checks req I eR eC x y 0 h
  have hgap := (RationalLPCertificate.checksLPGap_eq_true_iff m n _ _ _ x y 0).mp h
  have heq : finObjective I eC ⬝ᵥ x = finRhs req I eR ⬝ᵥ y := by
    obtain ⟨-, -, -, -, h0, h1⟩ := hgap
    linarith
  refine ⟨⟨hR, fun Q t hQt => ?_⟩, heq⟩
  rw [hobj, heq]
  exact objective_le_dual_of_checks req I eR eC x y 0 h Q t hQt

end Enumeration

end MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
