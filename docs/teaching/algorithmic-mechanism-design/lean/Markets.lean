/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.MechanismDesign.BundleRepresentation
import MathlibExt.GameTheory.MechanismDesign.SingleMindedRepresentation
import CSLibExt.Algorithms.Lean.Query.BundleQuery
import CSLibExt.GameTheory.SingleMindedGreedyBound
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Weeks 1–3: represent a market, check feasibility, query a bidder

Checked solutions for the exercises of weeks 1–3 of the algorithmic mechanism design course.
Teaching consumer of the library: concrete data only, every value computed by the library
definitions or derived from library theorems. Week 2's welfare-certificate exercises are in
`Welfare.lean`.
-/

namespace AlgorithmicMechanismDesign.Markets

open Finset
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleMinded

/-! ## Week 1. Represent one bidder -/

/-- **Exercise 1.1 (compute).** The request `{a, c} = {0, 2}` on three goods is satisfied by
exactly two bundles. -/
theorem ex1_1_supersets :
    (univ.filter fun S : Finset (Fin 3) => {0, 2} ⊆ S) = {{0, 2}, {0, 1, 2}} := by
  decide

theorem ex1_1_table :
    value ({0, 2} : Finset (Fin 3)) 9 {0, 1, 2} = 9 ∧ value ({0, 2} : Finset (Fin 3)) 9 {0, 1} = 0 :=
  ⟨value_of_subset (by decide), value_of_not_subset (by decide)⟩

/-- The explicit table has `2³ = 8` entries, `7` of them nonempty; the succinct code is three
bits and one scalar. -/
theorem ex1_1_sizes :
    Fintype.card (Finset (Fin 3)) = 8 ∧
      (univ.filter fun S : Finset (Fin 3) => S.Nonempty).card = 7 ∧
      BundleRepresentation.bundleBits ({0, 2} : Finset (Fin 3)) = ![true, false, true] := by
  refine ⟨by simp [Fintype.card_finset], ?_, by decide⟩
  rw [BundleRepresentation.card_nonempty_bundles]
  simp

/-- **Exercise 1.2 (prove).** Two different requests at the same nonzero value induce different
tables. -/
theorem ex1_2_distinct_tables {G : Type*} {S T : Finset G} {v : ℝ} (hv : v ≠ 0) (hST : S ≠ T) :
    value S v ≠ value T v := by
  rw [Ne, value_eq_value_iff]
  tauto

/-- A test bundle that separates `{a}` from `{a, b}` at value `9`: the bundle `{a}` itself. -/
theorem ex1_2_test_bundle :
    value ({0} : Finset (Fin 3)) 9 {0} = 9 ∧ value ({0, 1} : Finset (Fin 3)) 9 {0} = 0 :=
  ⟨value_of_subset (by decide), value_of_not_subset (by decide)⟩

/-- **Exercise 1.3 (refute).** At value zero, all requests induce the same table. -/
theorem ex1_3_zero_value : value ({0} : Finset (Fin 3)) 0 = value {1, 2} 0 :=
  (value_eq_value_iff _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)

/-- Real-valued scalars admit no injective encoding as finite bit strings, even on one good. -/
theorem ex1_3_no_finite_code :
    ¬ ∃ enc : {p : Finset (Fin 1) × ℝ // p.1.Nonempty} → List Bool, Function.Injective enc :=
  BundleRepresentation.not_exists_injective_list_bool

/-! ## Week 2. Separate allocation, welfare and payment -/

/-- **Exercise 2.1 (compute).** Two one-item requests for the same item are infeasible together,
although their sizes sum to the number of goods. -/
theorem ex2_1_disjointness :
    ¬ Cslib.GameTheory.SingleMinded.IsFeasible (![{0}, {0}] : Fin 2 → Finset (Fin 2)) {0, 1} ∧
      (({0} : Finset (Fin 2)).card + ({0} : Finset (Fin 2)).card = Fintype.card (Fin 2)) := by
  decide

/-- **Exercise 2.2 (prove).** The optimum dominates every feasible set, and welfare splits into
utilities plus revenue for any payments. -/
theorem ex2_2_opt_dominates {ι G : Type*} [DecidableEq ι] [DecidableEq G] (req : ι → Finset G)
    (bid : ι → ℝ) (order : List ι) {S : Finset ι} (hS : ∀ t ∈ S, t ∈ order)
    (hfeas : Cslib.GameTheory.SingleMinded.IsFeasible req S) :
    Cslib.GameTheory.SingleMinded.welfare bid S ≤
      Cslib.GameTheory.SingleMinded.optWelfare req bid order :=
  Cslib.GameTheory.SingleMinded.welfare_le_optWelfare req bid order hS hfeas

theorem ex2_2_accounting {ι : Type*} (bid pay : ι → ℝ) (S : Finset ι) :
    Cslib.GameTheory.SingleMinded.welfare bid S = ∑ i ∈ S, (bid i - pay i) + ∑ i ∈ S, pay i :=
  Cslib.GameTheory.SingleMinded.welfare_eq_sum_utility_add_revenue bid pay S

/-- **Exercise 2.3 (refute).** The empty market has optimum `0`; the inequality form
`OPT ≤ α · ALG` holds for every `α ≥ 1`, while the quotient `OPT / ALG` is meaningless. -/
theorem ex2_3_empty_market :
    Cslib.GameTheory.SingleMinded.optWelfare (fun _ : Fin 0 => (∅ : Finset (Fin 1)))
      (fun _ => (0 : ℚ)) [] = 0 ∧
    Cslib.GameTheory.SingleMinded.greedyWelfare (fun _ : Fin 0 => (∅ : Finset (Fin 1)))
      (fun _ => (0 : ℚ)) [] = 0 := by
  decide +kernel

/-! ## Week 3. Query a bidder -/

open Cslib.Query.BundleQuery

/-- The table of the single-minded type `({a, c}, 9)` over the integers, so that queries
evaluate by `decide`. -/
def v9 : Bundle 3 → ℤ := fun S => if ({0, 2} : Bundle 3) ⊆ S then 9 else 0

/-- It is the library's single-minded table, cast. -/
theorem v9_eq_value (S : Bundle 3) : ((v9 S : ℤ) : ℝ) = value ({0, 2} : Bundle 3) 9 S := by
  by_cases h : ({0, 2} : Bundle 3) ⊆ S
  · simp [v9, h, value_of_subset h]
  · simp [v9, h, value_of_not_subset h]

def twoEach : Fin 3 → ℤ := fun _ => 2

/-- **Exercise 3.1 (compute).** A value query returns one entry. At price `2` per item the
bidder strictly prefers `{a, c}` (utility `5`) to `{a, b, c}` (utility `3`); at zero prices both
are demanded. -/
theorem ex3_1_queries :
    (ask ({0, 2} : Bundle 3)).eval (valueOracle v9) = 9 ∧
      utility v9 twoEach {0, 2} = 5 ∧ utility v9 twoEach {0, 1, 2} = 3 ∧
      demandSet v9 twoEach = {{0, 2}} ∧ demandSet v9 (fun _ => 0) = {{0, 2}, {0, 1, 2}} := by
  decide

/-- The succinct description answers the same demand query without a table. -/
theorem ex3_1_succinct :
    singleMindedDemand ({0, 2} : Bundle 3) 9 (fun _ => 2) = {0, 2} := by
  norm_num [singleMindedDemand]

/-- **Exercise 3.2 (prove).** Querying all `2³` bundles answers every demand query, at a cost of
exactly `8` value queries. -/
theorem ex3_2_exhaustive (p : Fin 3 → ℤ) :
    IsDemand v9 p ((exhaustive p).eval (valueOracle v9)) ∧
      (exhaustive p).countQueries (valueOracle v9) = 8 :=
  ⟨isDemand_exhaustive v9 p, countQueries_exhaustive v9 p⟩

/-- Certify an answer by membership in the argmax, whatever the oracle's tie rule. -/
theorem ex3_2_certify (o : {ι : Type} → DemandQuery 3 ℤ ι → ι) (ho : IsDemandOracle v9 o) :
    o (.demand fun _ => 0) = {0, 2} ∨ o (.demand fun _ => 0) = {0, 1, 2} := by
  have h := ho.mem_demandSet (fun _ => 0)
  rw [(ex3_1_queries).2.2.2.2] at h
  simpa using h

/-- A program that asks one value query and answers `{a, c}`. -/
def askOnce : Cslib.FreeM (ValueQuery 3 ℤ) (Bundle 3) := do
  let _ ← ask ({0, 2} : Bundle 3)
  pure {0, 2}

/-- `v9` with one entry raised: `{a, b, c}` is now worth `10`. Still normalized and monotone. -/
def v9' : Bundle 3 → ℤ := fun S => v9 S + if S = univ then 1 else 0

/-- **Exercise 3.3 (refute).** One value query cannot tell `v9` from `v9'`: the transcripts
agree, so the outputs agree, and the answer is wrong for `v9'` at zero prices. -/
theorem ex3_3_indistinguishable :
    askOnce.eval (valueOracle v9') = askOnce.eval (valueOracle v9) ∧
      IsDemand v9 (fun _ => 0) (askOnce.eval (valueOracle v9)) ∧
      ¬ IsDemand v9' (fun _ => 0) (askOnce.eval (valueOracle v9')) := by
  have hagree : ∀ S ∈ queries v9 askOnce, v9 S = v9' S := by decide
  refine ⟨(eval_eq_of_agree askOnce hagree).1, by decide, ?_⟩
  rw [(eval_eq_of_agree askOnce hagree).1]
  decide

end AlgorithmicMechanismDesign.Markets
