/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.IMP.SyntacticVCG

/-!
# Syntactic verification-condition tests

The examples compare the generated lists with hand-computed first-order formulas.
-/

namespace Cslib.IMP.SyntacticVCG

open FirstOrder FirstOrder.Language

private abbrev TestFormula := Language.empty.Formula ℕ

private abbrev eqVar (x y : ℕ) : TestFormula := (Term.var x).equal (Term.var y)

-- Replacing free variable 1 by free variable 0 must not capture it at bound level 0.
example :
    conditions (eqVar 1 2) (.assign 1 (Term.var 0))
      (.all (.equal (Term.var (.inl 1)) (Term.var (.inr 0)))) =
    [(eqVar 1 2).imp (.all (.equal (Term.var (.inl 0)) (Term.var (.inr 0))))] := by
  simp only [conditions_assign]; rfl

-- For `0 := 1; 1 := 0` the final `0 = 1` reads as initial `1 = 1`, not `0 = 0`.
example :
    conditions (eqVar 0 2) (.seqAssign (.assign 0 (Term.var 1)) 1 (Term.var 0)) (eqVar 0 1) =
      [(eqVar 0 2).imp (eqVar 1 1)] := by
  simp only [conditions_seq_assign, conditions_assign]; rfl

-- `0 := 1; {0 = 2} if 1 = 2 then 0 := 2 else 2 := 1`, with postcondition `2 = 0`.
-- The cut is checked after the prefix and serves as the precondition in both branches.
example :
    conditions (eqVar 0 1)
        (.seq (.assign 0 (Term.var 1)) (eqVar 0 2)
          (.ite (eqVar 1 2) (.assign 0 (Term.var 2)) (.assign 2 (Term.var 1))))
        (eqVar 2 0) =
      [(eqVar 0 1).imp (eqVar 1 2),
       (eqVar 0 2 ⊓ eqVar 1 2).imp (eqVar 2 2),
       (eqVar 0 2 ⊓ (eqVar 1 2).not).imp (eqVar 1 0)] := by
  simp only [conditions_seq, conditions_ite, conditions_assign, List.cons_append, List.nil_append];
    rfl

-- Entry, exit and preservation for `while 1 = 2 do {0 = 1} 0 := 2`.
example :
    conditions (eqVar 0 2) (.whileLoop (eqVar 1 2) (eqVar 0 1) (.assign 0 (Term.var 2)))
        (eqVar 2 0) =
      [(eqVar 0 2).imp (eqVar 0 1),
       (eqVar 0 1 ⊓ (eqVar 1 2).not).imp (eqVar 2 0),
       (eqVar 0 1 ⊓ eqVar 1 2).imp (eqVar 2 1)] := by
  simp only [conditions_while_loop, conditions_assign]; rfl

-- The prefix and loop entry generate the same formula; both occurrences are kept.
example :
    conditions (eqVar 0 0)
        (.seq (.assign 1 (Term.var 2)) (eqVar 0 0)
          (.whileLoop (eqVar 1 2) (eqVar 0 0) (.assign 0 (Term.var 1))))
        (eqVar 2 0) =
      [(eqVar 0 0).imp (eqVar 0 0), (eqVar 0 0).imp (eqVar 0 0),
       (eqVar 0 0 ⊓ (eqVar 1 2).not).imp (eqVar 2 0),
       (eqVar 0 0 ⊓ eqVar 1 2).imp (eqVar 1 1)] := by
  simp only [conditions_seq, conditions_while_loop, conditions_assign, List.cons_append,
    List.nil_append]; rfl

-- A client that has established all the generated obligations can recover the entry obligation
-- without inspecting the body, or requiring a formula decision procedure.
example {L : Language} {Var : Type*} [DecidableEq Var] {b : Bool}
    (P S R Q : L.Formula Var) (body : AnnotatedCmd L Var b) (Proves : L.Formula Var → Prop)
    (h : ∀ φ ∈ conditions P (.whileLoop S R body) Q, Proves φ) : Proves (P.imp R) := by
  apply h
  rw [conditions_while_loop]
  exact List.mem_cons_self

end Cslib.IMP.SyntacticVCG
