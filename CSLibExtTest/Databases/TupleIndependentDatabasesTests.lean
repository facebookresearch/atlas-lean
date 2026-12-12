/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.TupleIndependentDatabases
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Tests for tuple-independent probabilistic databases

* On the database with no facts, the only world is empty, so a query has probability `1` when the
  empty database satisfies it and `0` otherwise.
* On the database with the single fact `R(5)` (relation `0`) of probability `1/3`, the Boolean
  conjunctive query `R(x)` holds exactly in the world that keeps the fact, so its probability is
  `1/3`.
-/

open Cslib.Databases.ConjunctiveQueries Cslib.Databases.TupleIndependent

namespace TupleIndependentDatabasesTests

/-- The database with no facts. -/
def empty : TupleIndependentDB where
  facts := ∅
  prob := fun _ => 0
  prob_nonneg := by simp
  prob_le_one := by simp

example (q : DB → Prop) [Decidable (q (database ∅))] :
    empty.queryProb q = if q (database ∅) then 1 else 0 := by
  classical
  unfold TupleIndependentDB.queryProb TupleIndependentDB.worldProb
  by_cases h : q (database ∅) <;> simp [empty, h, Finset.filter_singleton]

/-- The database with the single fact `R(5)`, of probability `1/3`. -/
def single : TupleIndependentDB where
  facts := {(0, [5])}
  prob := fun _ => 1 / 3
  prob_nonneg := fun _ _ => by norm_num
  prob_le_one := fun _ _ => by norm_num

/-- The Boolean conjunctive query `R(x)`. -/
def someR : CQ := ⟨[], [(0, [0])]⟩

example : single.queryProb (fun E => ∃ σ, Satisfies E someR σ) = 1 / 3 := by
  classical
  have hempty : ¬ ∃ σ, Satisfies (database ∅) someR σ := by
    rintro ⟨σ, hσ⟩
    simp [someR, Satisfies, database] at hσ
  have hfull : ∃ σ, Satisfies (database {(0, [5])}) someR σ :=
    ⟨fun _ => 5, by simp [someR, Satisfies, database]⟩
  have hpow : ({(0, [5])} : Finset (ℕ × List ℕ)).powerset = {∅, {(0, [5])}} := by decide
  unfold TupleIndependentDB.queryProb TupleIndependentDB.worldProb
  rw [show single.facts = {(0, [5])} from rfl, hpow, Finset.filter_insert,
    Finset.filter_singleton]
  simp [hempty, hfull, single]

-- The world probabilities of `single` sum to one.
example : ∑ B ∈ single.facts.powerset, single.worldProb B = 1 := single.sum_worldProb

end TupleIndependentDatabasesTests
