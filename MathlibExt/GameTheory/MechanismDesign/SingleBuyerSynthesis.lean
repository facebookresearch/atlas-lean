/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram
public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
public import MathlibExt.GameTheory.MechanismDesign.SingleBuyerLP
import Mathlib.Tactic.Linarith

/-!
# The single-buyer revenue program in the finite direct-mechanism semantics

The single-buyer revenue program `MathlibExt.GameTheory.MechanismDesign.SingleBuyerLP` uses a
probability of sale and a signed expected charge for each of `k` reports. This file identifies
that representation with the general finite direct-mechanism semantics of
`MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis` for one agent (`Unit`), type set
`Fin k`, and outcomes `Bool` (`true` means the buyer receives the item). A buyer of type `s`
values outcome `o` at `if o then val s else 0`.

Every rule of the general semantics, a lottery over `Bool` and a signed charge after each
report, corresponds to exactly one feasible mechanism of the revenue program, and back. Under
this correspondence the imported dominant-strategy predicate
`MathlibExt.GameTheory.MechanismDesign.IsDominantStrategyIncentiveCompatible` on contracts,
profile-by-profile participation `FiniteSynthesis.Participates`, and the expected objective
`FiniteSynthesis.objective` with charge weight `1` and allocation weight `0` coincide with
`SingleBuyerLP.Mechanism.IncentiveCompatible`, `SingleBuyerLP.Mechanism.IndividuallyRational`
and `SingleBuyerLP.Mechanism.revenue`, for all real rules and every probability distribution.
A report of zero prior weight stays available as a deviation; full support is not required.

`FiniteRevenueProgram.Mechanism` uses the same lottery and signed payment vector.
`optimal_program_of_checks` shows that the decoded certificate attains the dual value in that
program and bounds every real ex-post feasible competitor. The objective agrees for arbitrary
weights and is expected revenue for a probability law.

## Main results

* `SingleBuyerSynthesis.toRule_ofRule`, `SingleBuyerSynthesis.ofRule_toRule`: the two
  representations correspond one to one.
* `SingleBuyerSynthesis.dsic_iff`, `SingleBuyerSynthesis.participates_iff`,
  `SingleBuyerSynthesis.objective_eq`: the semantic predicates and the objective agree.
* `SingleBuyerSynthesis.optimal_rule_of_checks`: an accepted zero-gap certificate of the revenue
  program gives a rule that is dominant-strategy incentive compatible, participates, and
  maximizes the expected charge over every such rule of the general semantics.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.SingleBuyerSynthesis

open Convexity MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
open MathlibExt.GameTheory.MechanismDesign.SingleBuyerLP

variable {k : ℕ}

/-- One buyer, labelled by `Unit`, with type set `Fin k`. -/
abbrev Types (k : ℕ) : Unit → Type := fun _ => Fin k

/-- The report profile in which the buyer reports `j`. -/
def report (j : Fin k) : Reports (Types k) := fun _ => j

/-- Every report profile is the report of its only entry. -/
theorem report_apply_unit (r : Reports (Types k)) : report (r ()) = r := by
  funext u
  cases u
  rfl

/-- Report profiles of the single buyer are its reports. -/
def reportEquiv (k : ℕ) : Fin k ≃ Reports (Types k) where
  toFun := report
  invFun r := r ()
  left_inv _ := rfl
  right_inv := report_apply_unit

/-- Valuation of the outcome `o` by a buyer of type `s`: `val s` for the item, `0` without. -/
def itemValue (val : Fin k → ℝ) : ∀ i : Unit, Types k i → Bool → ℝ :=
  fun _ s o => if o then val s else 0

/-- The revenue-program mechanism of a general rule: the probability of `true` and the charge
after each report. -/
noncomputable def ofRule (f : Rule (Types k) Bool) : Mechanism k where
  alloc j := (f (report j)).1.weights true
  charge j := (f (report j)).2 ()

private theorem weights_true_add_false (w : StdSimplex ℝ Bool) :
    w.weights true + w.weights false = 1 := by
  have h := w.total_of_fintype
  rwa [Fintype.sum_bool] at h

/-- The mechanism of a general rule is feasible. -/
theorem ofRule_feasible (f : Rule (Types k) Bool) : (ofRule f).Feasible := fun j => by
  have h := weights_true_add_false (f (report j)).1
  have h0 := (f (report j)).1.weights_nonneg false
  exact ⟨(f (report j)).1.weights_nonneg true, by simp only [ofRule]; linarith⟩

/-- The allocation rows of a feasible mechanism are nonnegative. -/
theorem row_nonneg (M : Mechanism k) (hM : M.Feasible) (r : Reports (Types k))
    (o : Bool) : 0 ≤ (if o then M.alloc (r ()) else 1 - M.alloc (r ())) := by
  cases o
  · simp only [Bool.false_eq_true, ite_false, sub_nonneg]
    exact (hM _).2
  · exact (hM _).1

/-- The allocation rows sum to one. -/
theorem row_sum (M : Mechanism k) (r : Reports (Types k)) :
    ∑ o : Bool, (if o then M.alloc (r ()) else 1 - M.alloc (r ())) = 1 := by
  simp

/-- The general rule of a feasible mechanism: sale with probability `alloc j` and charge
`charge j` after the report `j`. -/
noncomputable def toRule (M : Mechanism k) (hM : M.Feasible) : Rule (Types k) Bool :=
  ruleOfRows (fun r o => if o then M.alloc (r ()) else 1 - M.alloc (r ()))
    (fun r _ => M.charge (r ())) (fun r o => row_nonneg M hM r o) (row_sum M)

/-- Reading a feasible mechanism through the general semantics returns it. -/
@[simp]
theorem ofRule_toRule (M : Mechanism k) (hM : M.Feasible) : ofRule (toRule M hM) = M := by
  cases M
  simp [ofRule, toRule, ruleOfRows, report]

/-- Every general rule, irrational probabilities included, is the rule of its mechanism. -/
@[simp]
theorem toRule_ofRule (f : Rule (Types k) Bool) : toRule (ofRule f) (ofRule_feasible f) = f := by
  funext r
  have hr := report_apply_unit r
  refine Prod.ext ?_ ?_
  · ext o
    cases o
    · have h := weights_true_add_false (f r).1
      simp only [toRule, ruleOfRows, StdSimplex.ofWeights_weights, Bool.false_eq_true, ite_false,
        ofRule, hr]
      linarith
    · simp [toRule, ruleOfRows, ofRule, hr]
  · funext u
    cases u
    simp [toRule, ruleOfRows, ofRule, hr]

/-- The contract payoff of the general semantics is the revenue program's utility of the
report. -/
theorem payoff_eq (val : Fin k → ℝ) (f : Rule (Types k) Bool) (s : Fin k)
    (r : Reports (Types k)) :
    payoff (itemValue val) () s (f r) = (ofRule f).utility val s (r ()) := by
  rw [← report_apply_unit r]
  simp only [payoff, itemValue, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
    mul_zero, add_zero, Mechanism.utility, ofRule, report]
  ring

private theorem update_unit (r : Reports (Types k)) (a : Fin k) :
    Function.update r () a = report a := by
  funext u
  cases u
  simp [report]

/-- **Incentives.** The imported dominant-strategy predicate on contracts holds exactly when the
revenue-program mechanism is incentive compatible, for every real rule. -/
theorem dsic_iff (val : Fin k → ℝ) (f : Rule (Types k) Bool) :
    IsDominantStrategyIncentiveCompatible (payoff (itemValue val)) f ↔
      (ofRule f).IncentiveCompatible val := by
  constructor
  · intro h i j
    have := h () (report i) j
    rwa [update_unit, payoff_eq, payoff_eq] at this
  · intro h u r a
    cases u
    rw [update_unit, payoff_eq, payoff_eq]
    exact h (r ()) a

/-- **Participation.** Profile-by-profile participation holds exactly when the revenue-program
mechanism is individually rational, for every real rule. -/
theorem participates_iff (val : Fin k → ℝ) (f : Rule (Types k) Bool) :
    Participates (itemValue val) f ↔ (ofRule f).IndividuallyRational val := by
  constructor
  · intro h i
    have := h () (report i)
    rwa [payoff_eq] at this
  · intro h u r
    cases u
    rw [payoff_eq]
    exact h (r ())

/-- **Objective.** The expected objective with charge weight `1` and allocation weight `0` is the
expected charge with weights `p.weights (report j)`, for every real rule and every prior. -/
theorem objective_eq (p : StdSimplex ℝ (Reports (Types k))) (f : Rule (Types k) Bool) :
    FiniteSynthesis.objective p (fun _ _ => 0) (fun _ _ => 1) f =
      (ofRule f).revenue (fun j => p.weights (report j)) := by
  simp only [FiniteSynthesis.objective, mul_zero, Finset.sum_const_zero, zero_add, one_mul,
    Fintype.sum_unique, Mechanism.revenue, ofRule]
  rw [← (reportEquiv k).sum_comp]
  rfl

/-- The predicates of a feasible mechanism's rule are those of the mechanism. -/
theorem dsic_toRule_iff (val : Fin k → ℝ) (M : Mechanism k) (hM : M.Feasible) :
    IsDominantStrategyIncentiveCompatible (payoff (itemValue val)) (toRule M hM) ↔
      M.IncentiveCompatible val := by
  rw [dsic_iff, ofRule_toRule]

/-- Participation of a feasible mechanism's rule is its individual rationality. -/
theorem participates_toRule_iff (val : Fin k → ℝ) (M : Mechanism k) (hM : M.Feasible) :
    Participates (itemValue val) (toRule M hM) ↔ M.IndividuallyRational val := by
  rw [participates_iff, ofRule_toRule]

/-- **Certified optimality in the general semantics.** If the checker accepts `x` and `y` at
zero gap for values `v` and weights `pq`, and the prior `p` puts weight `pq j` on the report `j`
(zero weights allowed), then the rule of the decoded mechanism is dominant-strategy incentive
compatible, participates, and has the largest expected charge among all dominant-strategy
incentive-compatible, participating real rules. -/
theorem optimal_rule_of_checks (v pq : Fin k → ℚ) (x : Fin (numCols k) → ℚ)
    (y : Fin (numRows k) → ℚ) (h : checks v pq x y 0 = true)
    (p : StdSimplex ℝ (Reports (Types k))) (hp : ∀ j, p.weights (report j) = (pq j : ℝ)) :
    ∃ hfeas : (decode fun c => (x c : ℝ)).Feasible,
      IsDominantStrategyIncentiveCompatible (payoff (itemValue fun i => (v i : ℝ)))
          (toRule _ hfeas) ∧
        Participates (itemValue fun i => (v i : ℝ)) (toRule _ hfeas) ∧
        ∀ f : Rule (Types k) Bool,
          IsDominantStrategyIncentiveCompatible (payoff (itemValue fun i => (v i : ℝ))) f →
          Participates (itemValue fun i => (v i : ℝ)) f →
            FiniteSynthesis.objective p (fun _ _ => 0) (fun _ _ => 1) f ≤
              FiniteSynthesis.objective p (fun _ _ => 0) (fun _ _ => 1) (toRule _ hfeas) := by
  obtain ⟨hfeas, hir, hic, -, hopt⟩ := optimal_of_checks v pq x y h
  have hpw : (fun j => p.weights (report j)) = fun j => (pq j : ℝ) := funext hp
  refine ⟨hfeas, (dsic_toRule_iff _ _ _).2 hic, (participates_toRule_iff _ _ _).2 hir,
    fun f hf hpf => ?_⟩
  rw [objective_eq, objective_eq, ofRule_toRule, hpw]
  exact hopt (ofRule f) (ofRule_feasible f) ((participates_iff _ f).1 hpf)
    ((dsic_iff _ f).1 hf)


/-! ### Certificates for the finite revenue program -/

private theorem programUtility_eq (v : Fin k → ℝ) :
    FiniteRevenueProgram.utility (itemValue v) = payoff (itemValue v) := by
  funext i j c
  simp only [FiniteRevenueProgram.utility, Taxation.quasilinearUtility,
    FiniteRevenueProgram.expectedValue, payoff, mul_comm]

/-- A one-buyer lottery mechanism is truthful in the finite revenue program exactly when
no type prefers a different allocation and charge in the one-item coordinates. -/
theorem program_dsic_iff (v : Fin k → ℝ) (f : FiniteRevenueProgram.Mechanism (Types k) Bool) :
    IsDominantStrategyIncentiveCompatible (FiniteRevenueProgram.utility (itemValue v)) f ↔
      (ofRule f).IncentiveCompatible v := by
  rw [programUtility_eq]
  exact dsic_iff v f

/-- The finite revenue program's ex-post IR condition is exactly nonnegative truthful utility
for each type in the one-item coordinates, including a type of prior weight zero. -/
theorem program_ir_iff (v : Fin k → ℝ) (f : FiniteRevenueProgram.Mechanism (Types k) Bool) :
    FiniteRevenueProgram.IsExPostIR (itemValue v) f ↔ (ofRule f).IndividuallyRational v := by
  unfold FiniteRevenueProgram.IsExPostIR
  rw [programUtility_eq]
  exact participates_iff v f

/-- The finite revenue program and the one-item coordinates give the same weighted signed charge.
It is expected revenue when the type weights are nonnegative and sum to one. -/
theorem program_revenue_eq (p : Fin k → ℝ) (f : FiniteRevenueProgram.Mechanism (Types k) Bool) :
    FiniteRevenueProgram.expectedRevenue (fun r => p (r ())) f = (ofRule f).revenue p := by
  simp only [FiniteRevenueProgram.expectedRevenue, Fintype.sum_unique, Mechanism.revenue, ofRule]
  rw [← (reportEquiv k).sum_comp]
  rfl

/-- A rational zero-gap certificate supplies an ex-post feasible one-item mechanism of the
finite revenue program. Its weighted revenue equals the dual value and bounds that of every
ex-post feasible real lottery mechanism, with no sign restriction on charges. For a probability
law this certifies maximum expected revenue; the law need not have full support. -/
theorem optimal_program_of_checks (v p : Fin k → ℚ) (x : Fin (numCols k) → ℚ)
    (y : Fin (numRows k) → ℚ) (h : checks v p x y 0 = true) :
    ∃ f : FiniteRevenueProgram.Mechanism (Types k) Bool,
      ofRule f = decode (fun c => (x c : ℝ)) ∧
      FiniteRevenueProgram.ExPostFeasible (itemValue fun j => (v j : ℝ))
        (FiniteRevenueProgram.ofMechanism f) ∧
      FiniteRevenueProgram.expectedRevenue (fun r => (p (r ()) : ℝ)) f =
        dotProduct (fun r => (rhs k r : ℝ)) (fun r => (y r : ℝ)) ∧
      ∀ g : FiniteRevenueProgram.Mechanism (Types k) Bool,
        FiniteRevenueProgram.ExPostFeasible (itemValue fun j => (v j : ℝ))
          (FiniteRevenueProgram.ofMechanism g) →
        FiniteRevenueProgram.expectedRevenue (fun r => (p (r ()) : ℝ)) g ≤
          FiniteRevenueProgram.expectedRevenue (fun r => (p (r ()) : ℝ)) f := by
  obtain ⟨hf, hir, hic, hv, hopt⟩ := optimal_of_checks v p x y h
  let f := toRule _ hf
  have hcoord : ofRule f = decode (fun c => (x c : ℝ)) := ofRule_toRule _ _
  refine ⟨f, hcoord, (FiniteRevenueProgram.exPostFeasible_ofMechanism_iff _ _).2 ⟨?_, ?_⟩,
    ?_, ?_⟩
  · exact (program_dsic_iff _ _).2 (hcoord.symm ▸ hic)
  · exact (program_ir_iff _ _).2 (hcoord.symm ▸ hir)
  · rw [program_revenue_eq (fun j => (p j : ℝ)) f, hcoord]
    exact hv
  · intro g hg
    obtain ⟨hgd, hgi⟩ := (FiniteRevenueProgram.exPostFeasible_ofMechanism_iff _ _).1 hg
    rw [program_revenue_eq (fun j => (p j : ℝ)) g, program_revenue_eq (fun j => (p j : ℝ)) f,
      hcoord]
    exact hopt (ofRule g) (ofRule_feasible g) ((program_ir_iff _ _).1 hgi)
      ((program_dsic_iff _ _).1 hgd)

end MathlibExt.GameTheory.MechanismDesign.SingleBuyerSynthesis
