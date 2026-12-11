/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LogicProgramming.NormalProgram.Semipositive

/-!
# Tests for semipositive finite ground normal programs with a fixed EDB

Acceptance checkpoints for the first slice: `allowed` from `present` and `not blocked` (A1),
positive recursion without a base fact (A2), agreement with `T_P` on definite programs (A3), and
rejection of negation over derived atoms including `p ← not p` (A4).
-/

namespace CSLibExtTest.Languages.LogicProgramming.Semipositive

open Cslib.LogicProgramming Cslib.LogicProgramming.NormalProgram

/-! ## A1: `allowed` from `present` and `not blocked` -/

/-- Ground atoms for A1: `present` and `blocked` are extensional, `allowed` is intensional. -/
private inductive A1
  | present
  | blocked
  | allowed
  deriving DecidableEq

open A1

/-- The semipositive rule `allowed ← present, not blocked`. -/
private def progA1 : NormalProgram A1 := {.ofLists allowed [present] [blocked]}

/-- The extensional atoms. -/
private def edbA1 : Finset A1 := {present, blocked}

/-- EDB input with `blocked` absent. -/
private def inputA1 : Finset A1 := {present}

/-- EDB input with `blocked` present. -/
private def inputA1blocked : Finset A1 := {present, blocked}

theorem tA1_isSemipositive : progA1.IsSemipositiveOn edbA1 := by
  decide

theorem tA1_closure : progA1.semipositiveClosure inputA1 = {present, allowed} := by
  decide

theorem tA1_closure_blocked : progA1.semipositiveClosure inputA1blocked = {present, blocked} := by
  decide

theorem tA1_edb_preserved :
    (progA1.semipositiveClosure inputA1) ∩ edbA1 = inputA1 := by
  decide

theorem tA1_blocked_absent : blocked ∉ progA1.semipositiveClosure inputA1 := by
  decide

theorem tA1_allowed_present : allowed ∈ progA1.semipositiveClosure inputA1 := by
  decide

theorem tA1_isFinModel : progA1.IsFinModel (progA1.semipositiveClosure inputA1) :=
  isFinModel_semipositiveClosure _ _

theorem tA1_isLeast :
    IsLeast {M | progA1.IsFinModel M ∧ M ∩ edbA1 = inputA1}
      (progA1.semipositiveClosure inputA1) :=
  isLeast_semipositiveClosure _ tA1_isSemipositive (by decide)

/-! ## A2: positive recursion without a base fact -/

/-- Two propositional atoms for A2-A4. -/
private inductive Atom
  | p
  | q
  deriving DecidableEq

open Atom

/-- Positive self-loop `p ← p` with no base fact. -/
private def recProg : NormalProgram Atom := {.ofLists p [p] []}

/-- Mutual positive recursion `p ← q, q ← p` with no base fact. -/
private def mutProg : NormalProgram Atom := {.ofLists p [q] [], .ofLists q [p] []}

theorem tA2_rec_isSemipositive : recProg.IsSemipositiveOn ∅ := by
  decide

theorem tA2_mut_isSemipositive : mutProg.IsSemipositiveOn ∅ := by
  decide

theorem tA2_rec_closure : recProg.semipositiveClosure ∅ = ∅ := by
  decide

theorem tA2_mut_closure : mutProg.semipositiveClosure ∅ = ∅ := by
  decide

theorem tA2_rec_no_fact : p ∉ recProg.semipositiveClosure ∅ := by
  decide

theorem tA2_mut_no_fact : p ∉ mutProg.semipositiveClosure ∅ ∧
    q ∉ mutProg.semipositiveClosure ∅ := by
  decide

/-! ## A3: all-positive programs agree with `T_P` -/

/-- The definite program `p. q ← p.` -/
private def defProg : NormalProgram Atom := {.ofLists p [] [], .ofLists q [p] []}

theorem tA3_isDefinite : defProg.IsDefinite := by
  decide

theorem tA3_isSemipositive : defProg.IsSemipositiveOn ∅ :=
  isSemipositiveOn_of_isDefinite_of_heads_disjoint _ tA3_isDefinite (by decide)

theorem tA3_step_eq (J : Finset Atom) :
    defProg.semipositiveStep ∅ J = defProg.finImmediateConsequence J :=
  semipositiveStep_eq_finImmediateConsequence_of_isDefinite_of_empty tA3_isDefinite J

theorem tA3_step_empty : defProg.semipositiveStep ∅ ∅ = {p} := by
  decide

theorem tA3_closure : defProg.semipositiveClosure ∅ = {p, q} := by
  decide

theorem tA3_closure_eq_iterate_T :
    defProg.semipositiveClosure ∅ =
      defProg.finImmediateConsequence (defProg.finImmediateConsequence ∅) := by
  decide

theorem tA3_iterate_succ (n : ℕ) :
    defProg.semipositiveIterate ∅ (n + 1) =
      defProg.finImmediateConsequence (defProg.semipositiveIterate ∅ n) :=
  semipositiveIterate_succ_eq_finImmediateConsequence_of_isDefinite_of_empty
    tA3_isDefinite n

/-! ## A4: negation over derived atoms fails the precondition -/

/-- The one-rule program `p ← not p`. -/
private def selfNeg : NormalProgram Atom := {.ofLists p [] [p]}

theorem tA4_self_not_semipositive_empty : ¬selfNeg.IsSemipositiveOn ∅ := by
  decide

theorem tA4_self_not_semipositive_full : ¬selfNeg.IsSemipositiveOn {p, q} := by
  decide

theorem tA4_self_not_semipositive_all (edb : Finset Atom) : ¬selfNeg.IsSemipositiveOn edb :=
  not_isSemipositiveOn_of_head_mem_neg selfNeg (Finset.mem_singleton_self _) (by decide) edb

/-- Negation of a derived atom: `q ← p, p ← not q` derives `q` then negates it. -/
private def derivedNeg : NormalProgram Atom :=
  {.ofLists q [p] [], .ofLists p [] [q]}

theorem tA4_derived_not_semipositive_empty : ¬derivedNeg.IsSemipositiveOn ∅ := by
  decide

theorem tA4_derived_not_semipositive_all (edb : Finset Atom) :
    ¬derivedNeg.IsSemipositiveOn edb :=
  not_isSemipositiveOn_of_neg_mem_heads (r := GroundRule.ofLists p [] [q]) (a := q)
    derivedNeg (by decide) (by decide) (by decide) edb

end CSLibExtTest.Languages.LogicProgramming.Semipositive
