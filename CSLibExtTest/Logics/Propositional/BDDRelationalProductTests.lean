/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.BDD.RelationalProduct
import CSLibExt.Logics.Propositional.BDDOrder

/-!
# Tests for the relational product of ROBDDs

Check truth tables and an exact two-variable abstraction through the public BDD API,
independently of the specification theorem. Then use the theorem as a client.
-/

set_option autoImplicit false

namespace CSLibExtTest.Logics.Propositional.BDDRelationalProduct

open Cslib.Logic Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.BDD

private def atomBDD (i : Nat) : BDD := node i (leaf false) (leaf true)

-- `x₀ ↔ x₁`, conjoined with `x₁` and projected to `x₀`, yields `x₀`.
-- Arbitrary `σ` also checks that neither the incoming value of `x₁` nor unrelated values matter.
example (σ : Nat → Bool) :
    (existsVar 1 (apply (· && ·) (node 0 (node 1 (leaf true) (leaf false)) (atomBDD 1))
      (atomBDD 1))).eval σ = true ↔ σ 0 = true := by
  rw [eval_existsVar]
  cases h : σ 0 <;> simp [eval_apply, atomBDD, Function.update_of_ne, h]

-- The two operands must agree on a single witness: `¬x₁` and `x₁` cannot both hold.
example (σ : Nat → Bool) :
    (existsVar 1 (apply (· && ·) (node 1 (leaf true) (leaf false)) (atomBDD 1))).eval σ =
      false := by
  rw [← Bool.not_eq_true, eval_existsVar]
  rintro ⟨b, hb⟩
  cases b <;> simp [eval_apply, atomBDD] at hb

-- With no variables quantified, conjoining with a true leaf leaves `x₀` unchanged.
example (σ : Nat → Bool) :
    (([] : List Nat).foldr existsVar (apply (· && ·) (atomBDD 0) (leaf true))).eval σ = σ 0 := by
  cases h : σ 0 <;> simp [eval_apply, atomBDD, h]

-- A constant-false operand makes the result false, regardless of the witness.
example (σ : Nat → Bool) :
    (existsVar 1 (apply (· && ·) (atomBDD 1) (leaf false))).eval σ = false := by
  rw [← Bool.not_eq_true, eval_existsVar]
  simp [eval_apply]

private def x : Proposition Nat := .atom 0
private def p : Proposition Nat := .atom 1
private def q : Proposition Nat := .atom 2

-- Conjoin `x₀ ∧ x₁` and `x₁ ∧ x₂`, then remove both `x₁` and `x₂`.
-- The only pair of successful witnesses for `x₀ = true` is `(true, true)`.
-- Check the exact ROBDD, not just satisfiability.
example :
    ([1, 2].foldr existsVar (apply (· && ·) (ofProposition (x ∧ p : Proposition Nat))
      (ofProposition (p ∧ q : Proposition Nat)))) = ofProposition x := by
  have h := isROBDD_apply (· && ·) (isROBDD_ofProposition (x ∧ p : Proposition Nat))
    (isROBDD_ofProposition (p ∧ q : Proposition Nat))
  have h₂ := isROBDD_existsVar 2 h.orderedFrom
  refine (eq_iff_eval_eq (isROBDD_existsVar 1 h₂.orderedFrom) (isROBDD_ofProposition x)).mpr ?_
  intro σ
  apply Bool.eq_iff_iff.mpr
  simp only [eval_existsVar, eval_apply, eval_ofProposition, x, p, q,
    Proposition.evalBool_and, Proposition.evalBool_atom]
  cases h₀ : σ 0 <;> simp [Function.update_of_ne, h₀]

-- A client can use the semantics with a hand-picked witness and supply ROBDD certificates
-- for the separate reducedness and ordering guarantee.
example :
    let r := [1, 2].foldr existsVar (apply (· && ·) (ofProposition (x ∧ p : Proposition Nat))
      (ofProposition (p ∧ q : Proposition Nat)))
    r.eval (fun i ↦ i == 0) = true ∧ IsROBDD r := by
  have hf : DependsOn (ofProposition (x ∧ p : Proposition Nat)).eval
      {i : Nat | i ∈ ([0] : List Nat) ∨ i ∈ ([1, 2] : List Nat)} := by
    intro σ τ h
    simp only [eval_ofProposition, x, p, Proposition.evalBool_and, Proposition.evalBool_atom]
    rw [h 0 (Or.inl (by simp)), h 1 (Or.inr (by simp))]
  have hg : DependsOn (ofProposition (p ∧ q : Proposition Nat)).eval
      {i : Nat | i ∈ ([1, 2] : List Nat)} := by
    intro σ τ h
    simp only [eval_ofProposition, p, q, Proposition.evalBool_and, Proposition.evalBool_atom]
    rw [h 1 (by simp), h 2 (by simp)]
  have htf := isROBDD_ofProposition (x ∧ p : Proposition Nat)
  have htg := isROBDD_ofProposition (p ∧ q : Proposition Nat)
  have h := relational_product_spec [0] [1, 2] (by simp) htf.orderedFrom htg.orderedFrom hf hg
  refine ⟨(h.1 _).mpr ⟨fun _ ↦ true, ?_, ?_, ?_⟩, (h.2 htf htg).1⟩
  · simp
  · simp [eval_ofProposition, x, p]
  · simp [eval_ofProposition, p, q]

end CSLibExtTest.Logics.Propositional.BDDRelationalProduct
