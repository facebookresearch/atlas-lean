/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleBuyerSynthesis
meta import MathlibExt.GameTheory.MechanismDesign.SingleBuyerSynthesis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the single-buyer bridge to the finite direct-mechanism semantics

Values `1` and `3`. Under the uniform prior an accepted certificate gives an optimal rule of the
general semantics. Under the point mass on the high type, full extraction participates but is
not dominant-strategy incentive compatible: the low report, of prior weight zero, is still a
profitable deviation.
-/

open Convexity MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
open MathlibExt.GameTheory.MechanismDesign.SingleBuyerLP
open MathlibExt.GameTheory.MechanismDesign.SingleBuyerSynthesis

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleBuyerSynthesis

/-- Values `1` and `3`. -/
def values2 : Fin 2 → ℚ := ![1, 3]

/-- Equal weights. -/
def prior2 : Fin 2 → ℚ := ![1 / 2, 1 / 2]

/-- The posted price `3`. -/
def primal2 : Fin (numCols 2) → ℚ := encodeQ ![0, 1] ![0, 3]

/-- Its dual certificate. -/
def dual2 : Fin (numRows 2) → ℚ := dualQ ![0, 3 / 2] ![1, 0] ![![0, 0], ![1 / 2, 0]]

theorem accepted2 : checks values2 prior2 primal2 dual2 0 = true := by
  decide +kernel

#guard checks values2 prior2 primal2 dual2 0

/-- The uniform prior on the two report profiles. -/
noncomputable def uniform : StdSimplex ℝ (Reports (Types 2)) :=
  StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]
    norm_num)

theorem uniform_weights (j : Fin 2) : uniform.weights (report j) = (prior2 j : ℝ) := by
  fin_cases j <;> simp [uniform, prior2]

/-- The accepted certificate gives a rule of the general semantics that is optimal among all
dominant-strategy incentive-compatible, participating real rules. -/
example : ∃ g : Rule (Types 2) Bool,
    IsDominantStrategyIncentiveCompatible (payoff (itemValue fun i => (values2 i : ℝ))) g ∧
      Participates (itemValue fun i => (values2 i : ℝ)) g ∧
      ∀ f : Rule (Types 2) Bool,
        IsDominantStrategyIncentiveCompatible (payoff (itemValue fun i => (values2 i : ℝ))) f →
        Participates (itemValue fun i => (values2 i : ℝ)) f →
          FiniteSynthesis.objective uniform (fun _ _ => 0) (fun _ _ => 1) f ≤
            FiniteSynthesis.objective uniform (fun _ _ => 0) (fun _ _ => 1) g := by
  obtain ⟨hfeas, hd, hp, hopt⟩ :=
    optimal_rule_of_checks values2 prior2 primal2 dual2 accepted2 uniform uniform_weights
  exact ⟨_, hd, hp, hopt⟩

/-! ### Zero prior weight -/

/-- Full extraction: each report receives the item and pays its value. -/
noncomputable def fullExtraction : Mechanism 2 where
  alloc := ![1, 1]
  charge := ![1, 3]

theorem fullExtraction_feasible : fullExtraction.Feasible := fun j => by
  fin_cases j <;> simp [fullExtraction]

/-- The point mass on the high report: the low report has prior weight zero. -/
noncomputable def highOnly : StdSimplex ℝ (Reports (Types 2)) := StdSimplex.single (report 1)

example : highOnly.weights (report 0) = 0 := by
  simp [highOnly, report, funext_iff]

/-- Full extraction participates. -/
example : Participates (itemValue fun i => (values2 i : ℝ))
    (toRule fullExtraction fullExtraction_feasible) := by
  rw [participates_toRule_iff]
  intro i
  fin_cases i <;> simp [Mechanism.utility, fullExtraction, values2]

/-- Full extraction is not dominant-strategy incentive compatible, whatever the prior: the high
type gains by reporting low. -/
example : ¬ IsDominantStrategyIncentiveCompatible (payoff (itemValue fun i => (values2 i : ℝ)))
    (toRule fullExtraction fullExtraction_feasible) := by
  rw [dsic_toRule_iff]
  intro h
  have := h 1 0
  simp [Mechanism.utility, fullExtraction, values2] at this

/-- Under the point mass, the objective of full extraction is the high charge `3`. -/
example : FiniteSynthesis.objective highOnly (fun _ _ => 0) (fun _ _ => 1)
    (toRule fullExtraction fullExtraction_feasible) = 3 := by
  rw [objective_eq, ofRule_toRule]
  simp [Mechanism.revenue, Fin.sum_univ_two, highOnly, report, Finsupp.single_apply,
    funext_iff, fullExtraction]

/-! ### Round trip of an arbitrary rule -/

example (f : Rule (Types 2) Bool) : toRule (ofRule f) (ofRule_feasible f) = f := toRule_ofRule f

example (f : Rule (Types 2) Bool) :
    IsDominantStrategyIncentiveCompatible (payoff (itemValue fun i => (values2 i : ℝ))) f ↔
      (ofRule f).IncentiveCompatible fun i => (values2 i : ℝ) := dsic_iff _ f


/-! ### Replay in the finite revenue program's own coordinates -/

/-- The price-3 certificate attains revenue `3/2` and bounds all real, ex-post feasible
lottery mechanisms in the finite revenue program, not just coordinate vectors over `ℚ`. -/
example : ∃ f : FiniteRevenueProgram.Mechanism (Types 2) Bool,
    FiniteRevenueProgram.ExPostFeasible (itemValue fun i => (values2 i : ℝ))
      (FiniteRevenueProgram.ofMechanism f) ∧
    FiniteRevenueProgram.expectedRevenue (fun r => (prior2 (r ()) : ℝ)) f = 3 / 2 ∧
    ∀ g : FiniteRevenueProgram.Mechanism (Types 2) Bool,
      FiniteRevenueProgram.ExPostFeasible (itemValue fun i => (values2 i : ℝ))
        (FiniteRevenueProgram.ofMechanism g) →
      FiniteRevenueProgram.expectedRevenue (fun r => (prior2 (r ()) : ℝ)) g ≤ 3 / 2 := by
  obtain ⟨f, hcoord, hf, _, hop⟩ := optimal_program_of_checks values2 prior2 primal2 dual2 accepted2
  have hv : FiniteRevenueProgram.expectedRevenue (fun r => (prior2 (r ()) : ℝ)) f = 3 / 2 := by
    rw [program_revenue_eq (fun j => (prior2 j : ℝ)), hcoord, primal2, decode_cast_encodeQ]
    norm_num [Mechanism.revenue, Fin.sum_univ_two, ofRat, prior2]
  exact ⟨f, hf, hv, fun g hg => (hop g hg).trans_eq hv⟩

/-- Full extraction satisfies the program's participation test, but is not ex-post feasible:
the high buyer gains by reporting low, even if only the high type has positive weight. -/
example :
    let f := toRule fullExtraction fullExtraction_feasible
    let v := itemValue fun i => (values2 i : ℝ)
    FiniteRevenueProgram.IsExPostIR v f ∧
      ¬ FiniteRevenueProgram.ExPostFeasible v (FiniteRevenueProgram.ofMechanism f) := by
  dsimp only
  constructor
  · rw [program_ir_iff, ofRule_toRule]
    intro i
    fin_cases i <;> simp [Mechanism.utility, fullExtraction, values2]
  · intro h
    have hi := (program_dsic_iff _ _).mp ((FiniteRevenueProgram.exPostFeasible_ofMechanism_iff
      _ _).mp h).1
    rw [ofRule_toRule] at hi
    have := hi 1 0
    simp [Mechanism.utility, fullExtraction, values2] at this

/-- Two different mixed rows with a subsidy at one report distinguish true-type valuation,
the sign of the charge, and revenue weighted by the actual profile. -/
example :
    let M := ofRat (![1 / 4, 2 / 3] : Fin 2 → ℚ) ![-2, 3]
    ∃ hf : M.Feasible,
      FiniteRevenueProgram.utility (itemValue fun i => (values2 i : ℝ)) () 1
        (toRule M hf (report 0)) = 11 / 4 ∧
      FiniteRevenueProgram.expectedRevenue (fun r => if r () = 0 then 1 / 4 else 3 / 4)
        (toRule M hf) = 7 / 4 := by
  dsimp only
  have hf : (ofRat (![1 / 4, 2 / 3] : Fin 2 → ℚ) ![-2, 3]).Feasible := by
    intro j
    fin_cases j <;> norm_num [ofRat]
  refine ⟨hf, ?_, ?_⟩
  · norm_num [FiniteRevenueProgram.utility, FiniteRevenueProgram.expectedValue,
      Taxation.quasilinearUtility, itemValue, toRule, ruleOfRows, report, ofRat, values2]
  · rw [program_revenue_eq (fun j : Fin 2 => if j = 0 then 1 / 4 else 3 / 4), ofRule_toRule]
    norm_num [Mechanism.revenue, Fin.sum_univ_two, ofRat]

end MathlibExtTest.GameTheory.MechanismDesign.SingleBuyerSynthesis
