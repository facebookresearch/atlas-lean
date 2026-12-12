/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.MoserTardos

/-!
# Moser–Tardos run specification (tests)

Concrete checks of `VariableModel.run_specification` on a two-variable, three-event model:
table marginals and independence, event occurrence, dependency adjacency, the initial prefix,
two resampling steps for distinct events, stopping, and stopped-prefix stability.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.MoserTardos

open Cslib.Algorithms.Lean.MoserTardos MeasureTheory ProbabilityTheory

/-- Test values: each variable holds a Boolean. -/
abbrev Values (_ : Bool) := Bool

/-- Test model: events `0` and `1` test the left variable, event `2` the right one. -/
def model : VariableModel Bool (Fin 3) Values where
  vbl e := {e == 2}
  bad e := {a | a ⟨e == 2, by simp⟩ = true}
  measurableSet_bad _ := (measurableSet_singleton true).preimage (measurable_pi_apply _)

/-- Occurrence in the test model reads the tested variable. -/
theorem holds_iff_event_bit (σ : Bool → Bool) (e : Fin 3) :
    model.Holds σ e ↔ σ (e == 2) = true :=
  model.holds_iff_mem_bad_of_agrees e (a := fun v ↦ σ v) (fun _ ↦ rfl)

/-- Test selection on the current bits; `rightFirst` breaks the two-event tie. -/
def pick (rightFirst : Bool) : Bool → Bool → Option (Fin 3)
  | true, true => some (if rightFirst then 2 else 0)
  | true, false => some 0
  | false, true => some 2
  | false, false => none

/-- Test rule: a table-aware seed breaks ties; validity is by case analysis. -/
def rule : SelectionRule model Bool where
  choose seed T k _ :=
    pick (seed != T (false, k false + 1)) (T (false, k false)) (T (true, k true))
  valid seed T k _ := by
    have h (e : Fin 3) :
        model.Holds (fun v ↦ T (v, k v)) e ↔ T (e == 2, k (e == 2)) = true :=
      holds_iff_event_bit _ e
    cases hL : T (false, k false) <;> cases hR : T (true, k true) <;>
      cases hNext : (seed != T (false, k false + 1)) <;> simp_all +decide [pick]
    all_goals
      intro e
      cases he : (e == 2) <;> simp_all

/-- Test table: column zero reads `true`, later columns `false`. -/
def T : ResamplingTable Values := fun c ↦ c.2 == 0

/-- Test table with every entry `false`. -/
def Tfalse : ResamplingTable Values := fun _ ↦ false

/-- Test laws: each variable almost surely equals its own index. -/
noncomputable def μ (v : Bool) : Measure (Values v) := Measure.dirac v

/-- Test laws are probability measures. -/
instance (v : Bool) : IsProbabilityMeasure (μ v) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.dirac v))

/-- Column zero of the left variable has law `μ false`. -/
theorem marginal_false_zero :
    Measure.map (fun t : ResamplingTable Values ↦ t (false, 0))
      (resamplingTableMeasure μ) = μ false := by
  have h := VariableModel.run_specification model μ rule
  exact h.1 (false, 0)

/-- Noninitial columns keep their variable's law. -/
theorem marginal_true_two :
    Measure.map (fun t : ResamplingTable Values ↦ t (true, 2))
      (resamplingTableMeasure μ) = μ true := by
  have h := VariableModel.run_specification model μ rule
  exact h.1 (true, 2)

/-- The left column-zero law is the Dirac law at `false`. -/
theorem marginal_false_zero_dirac :
    Measure.map (fun t : ResamplingTable Values ↦ t (false, 0))
      (resamplingTableMeasure μ) = Measure.dirac false :=
  marginal_false_zero

/-- The test table coordinates are mutually independent. -/
theorem table_indep :
    iIndepFun (fun c : Bool × ℕ ↦ fun t : ResamplingTable Values ↦ t c)
      (resamplingTableMeasure μ) := by
  have h := VariableModel.run_specification model μ rule
  exact h.2.1

/-- Nondegenerate test law: a fair coin on `Bool`. -/
noncomputable def ν (_ : Bool) : Measure Bool :=
  (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

/-- The fair-coin law is a probability measure. -/
instance (v : Bool) : IsProbabilityMeasure (ν v) := by
  refine ⟨?_⟩
  have ht : Measure.dirac true (Set.univ : Set Bool) = 1 := by simp
  have hf : Measure.dirac false (Set.univ : Set Bool) = 1 := by simp
  simp only [ν, smul_apply, add_apply, smul_eq_mul, ht, hf]
  have h2 : (1 : ENNReal) + 1 = 2 := one_add_one_eq_two
  rw [h2]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- The fair-coin table is a probability space. -/
instance : IsProbabilityMeasure (resamplingTableMeasure ν) :=
  Measure.instIsProbabilityMeasureForallInfinitePi _

/-- Column zero of the left variable has the fair-coin law. -/
theorem marginal_fair_zero :
    Measure.map (fun t : ResamplingTable Values ↦ t (false, 0))
      (resamplingTableMeasure ν) = ν false := by
  have h := VariableModel.run_specification model ν rule
  exact h.1 (false, 0)

/-- The fair coin lands `true` with probability one half. -/
theorem fair_coin_true : ν false {true} = (2 : ENNReal)⁻¹ := by
  simp [ν, smul_apply, add_apply, smul_eq_mul]

/-- The left column-zero entry is `true` with probability one half. -/
theorem table_cylinder_true_half :
    resamplingTableMeasure ν {T : ResamplingTable Values | T (false, 0) = true}
      = (2 : ENNReal)⁻¹ := by
  have hm : Measure.map (fun t : ResamplingTable Values ↦ t (false, 0))
      (resamplingTableMeasure ν) = ν false :=
    (VariableModel.run_specification model ν rule).1 (false, 0)
  have hcongr := congrArg (fun m : Measure Bool ↦ m {true}) hm
  rw [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)] at hcongr
  have hset : (fun t : ResamplingTable Values ↦ t (false, 0)) ⁻¹' {true}
      = {T : ResamplingTable Values | T (false, 0) = true} := by
    ext T
    simp
  rw [hset, fair_coin_true] at hcongr
  exact hcongr

/-- The fair-coin table coordinates are mutually independent. -/
theorem table_indep_fair :
    iIndepFun (fun c : Bool × ℕ ↦ fun t : ResamplingTable Values ↦ t c)
      (resamplingTableMeasure ν) := by
  have h := VariableModel.run_specification model ν rule
  exact h.2.1

/-- Two distinct fair-coin coordinates have the product law. -/
theorem pair_prod_law :
    Measure.map (fun T : ResamplingTable Values ↦ (T (false, 0), T (true, 1)))
      (resamplingTableMeasure ν) = (ν false).prod (ν true) := by
  have h := VariableModel.run_specification model ν rule
  have hp : IndepFun (fun T : ResamplingTable Values ↦ T (false, 0))
      (fun T : ResamplingTable Values ↦ T (true, 1)) (resamplingTableMeasure ν) :=
    h.2.1.indepFun (by decide)
  have hmap := hp.map_prod_eq_prod_map_map
    (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable
  rw [h.1 (false, 0), h.1 (true, 1)] at hmap
  exact hmap

/-- Occurrence in the test model, through the specification. -/
theorem holds_spec (σ : Bool → Bool) (e : Fin 3) :
    model.Holds σ e ↔ (fun v : model.vbl e ↦ σ v) ∈ model.bad e := by
  have h := VariableModel.run_specification model μ rule
  exact h.2.2.1 σ e

/-- Event `0` holds on the all-`true` assignment. -/
theorem holds_all_true_zero : model.Holds (fun _ ↦ true) 0 := by
  rw [holds_iff_event_bit]

/-- Event `2` does not hold on the all-`false` assignment. -/
theorem not_holds_all_false_two : ¬model.Holds (fun _ ↦ false) 2 := by
  rw [holds_iff_event_bit]
  decide

/-- Events `0` and `1` are adjacent, sharing the left variable. -/
theorem adj_zero_one : model.dependencyGraph.Adj 0 1 := by
  have h := (VariableModel.run_specification model μ rule).2.2.2.1 0 1
  rw [h]
  decide

/-- Events `0` and `2` are not adjacent: disjoint variables. -/
theorem not_adj_zero_two : ¬model.dependencyGraph.Adj 0 2 := by
  have h := (VariableModel.run_specification model μ rule).2.2.2.1 0 2
  rw [h]
  decide

/-- Adjacency is irreflexive at event `0`. -/
theorem not_adj_zero_zero : ¬model.dependencyGraph.Adj 0 0 := by
  have h := (VariableModel.run_specification model μ rule).2.2.2.1 0 0
  rw [h]
  decide

/-- The run starts with zero counts and an empty log. -/
theorem run_zero : model.run rule false T 0 = ⟨fun _ ↦ 0, []⟩ := by
  have h := (VariableModel.run_specification model μ rule).2.2.2.2 false T
  exact h.1

/-- The first choice resamples event `0`. -/
theorem step_zero_picks_zero :
    rule.choose false T (model.run rule false T 0).count
      (model.run rule false T 0).log = some 0 := rfl

/-- The first chosen event holds before its resampling. -/
theorem step_zero_holds :
    model.Holds (fun v ↦ T (v, (model.run rule false T 0).count v)) 0 := by
  have h := (VariableModel.run_specification model μ rule).2.2.2.2 false T
  exact ((h.2 0).1 0 step_zero_picks_zero).1

/-- The first step advances only the left variable and logs event `0`. -/
theorem step_zero_run :
    model.run rule false T 1 =
      ⟨fun v ↦ if v ∈ model.vbl 0 then (model.run rule false T 0).count v + 1
        else (model.run rule false T 0).count v,
        (model.run rule false T 0).log ++ [0]⟩ := by
  have h := (VariableModel.run_specification model μ rule).2.2.2.2 false T
  exact (((h.2 0).1 0 step_zero_picks_zero).2.1)

/-- The first log entry is event `0`. -/
theorem step_zero_log : model.executionLog rule false T 0 = some 0 := by
  have h := (VariableModel.run_specification model μ rule).2.2.2.2 false T
  exact (((h.2 0).1 0 step_zero_picks_zero).2.2)

/-- After the first step, only the left variable advanced. -/
theorem count_after_one :
    (model.run rule false T 1).count false = 1 ∧
    (model.run rule false T 1).count true = 0 := by
  rw [step_zero_run]
  decide

/-- The second choice resamples event `2`. -/
theorem step_one_picks_two :
    rule.choose false T (model.run rule false T 1).count
      (model.run rule false T 1).log = some 2 := rfl

/-- The second step advances only the right variable and logs event `2`. -/
theorem step_one_run :
    model.run rule false T (1 + 1) =
      ⟨fun v ↦ if v ∈ model.vbl 2 then (model.run rule false T 1).count v + 1
        else (model.run rule false T 1).count v,
        (model.run rule false T 1).log ++ [2]⟩ := by
  have h := (VariableModel.run_specification model μ rule).2.2.2.2 false T
  exact (((h.2 1).1 2 step_one_picks_two).2.1)

/-- The second log entry is event `2`. -/
theorem step_one_log : model.executionLog rule false T 1 = some 2 := by
  have h := (VariableModel.run_specification model μ rule).2.2.2.2 false T
  exact (((h.2 1).1 2 step_one_picks_two).2.2)

/-- After two resamplings the rule stops. -/
theorem stop_two_choose_none :
    rule.choose false T (model.run rule false T 2).count
      (model.run rule false T 2).log = none := rfl

/-- At the stop, no event holds. -/
theorem stop_two_no_holds (e : Fin 3) :
    ¬model.Holds (fun v ↦ T (v, (model.run rule false T 2).count v)) e := by
  have h := (VariableModel.run_specification model μ rule).2.2.2.2 false T
  exact ((h.2 2).2.1.mp stop_two_choose_none) e

/-- On the all-`false` table, no event holds at the start. -/
theorem empty_table_no_holds (e : Fin 3) :
    ¬model.Holds
      (fun v ↦ Tfalse (v, (model.run rule false Tfalse 0).count v)) e := by
  simp [holds_iff_event_bit, Tfalse]

/-- With no event holding, the rule stops immediately. -/
theorem empty_table_stops :
    rule.choose false Tfalse (model.run rule false Tfalse 0).count
      (model.run rule false Tfalse 0).log = none := by
  have h := (VariableModel.run_specification model μ rule).2.2.2.2 false Tfalse
  exact (h.2 0).2.1.mpr (fun e ↦ empty_table_no_holds e)

/-- Past the stop, prefixes stay put and every later execution-log entry is `none`. -/
theorem stopped_prefix_stable (k : ℕ) :
    model.run rule false T (2 + k) = model.run rule false T 2 ∧
    model.executionLog rule false T (2 + k) = none := by
  have h := (VariableModel.run_specification model μ rule).2.2.2.2 false T
  exact (h.2 2).2.2 stop_two_choose_none k

/-- The run at step `5` already equals the run at step `2`. -/
theorem run_two_eq_run_five :
    model.run rule false T 2 = model.run rule false T 5 :=
  (stopped_prefix_stable 3).1.symm

/-- There is no third log entry. -/
theorem log_two_none : model.executionLog rule false T 2 = none :=
  (stopped_prefix_stable 0).2

end CSLibExtTest.ComputerScience.MoserTardos
