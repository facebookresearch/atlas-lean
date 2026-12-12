/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Diagnosing an unknown transition column with single-marker experiments -/

@[expose] public section
namespace MarkerFit
open Finset Polynomial

/-- **A diagnostic observes one acceptance bit after an ordinary prefix, marker and suffix.**
The marker transition is given by a table on states. Each test uses it exactly once.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
specifies DFA evaluation. Defined here. -/
def bad {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)] (d : Q → Q)
    (x : List A × List A × Bool) := decide (M.evalFrom (d (M.eval x.1)) x.2.1 ∈ M.accept) != x.2.2

/-- **A local score charges only the tests whose prefix reaches the chosen state.**
For one hypothesized marker target, the charge is the number of discrepancies with the
recorded suffix verdicts. Duplicate observations count with their multiplicity.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
deterministic word actions. Defined here. -/
def cost {A Q : Type*} [DecidableEq Q] (M : DFA A Q) [DecidablePred (· ∈ M.accept)]
    (xs : List (List A × List A × Bool)) (q r : Q) :=
  xs.countP (fun x => decide (M.eval x.1=q) && bad M (fun _ => r) x)

/-- **The diagnostic polynomial multiplies one local error inventory per prefix state.**
An unobserved state contributes its full number of possible targets to the constant term.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic transitions. Defined here. -/
noncomputable def inventory {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q)
    [DecidablePred (· ∈ M.accept)] (xs : List (List A × List A × Bool)) : ℕ[X] :=
  ∏ q : Q, ∑ r : Q, X^(cost M xs q r)

/-- **Each coefficient counts the marker tables with exactly that many failed diagnostics.**
In particular, zero-error tables are counted by the product of the local zero-cost
candidate counts. Such a table exists precisely when every state has a locally consistent
target. Other input letters keep their original transitions throughout.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes deterministic word evaluation. Proved here. -/
theorem diagnosis {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q)
    [DecidablePred (· ∈ M.accept)] (xs : List (List A × List A × Bool)) :
    (∀ k,(inventory M xs).coeff k=(univ.filter (fun d : Q → Q => xs.countP (bad M d)=k)).card) ∧
    (inventory M xs).coeff 0=(∏ q : Q,(univ.filter (fun r => cost M xs q r=0)).card) ∧
    ((∃ d : Q → Q,xs.countP (bad M d)=0) ↔ ∀ q,∃ r,cost M xs q r=0) := by
  classical
  have total (d : Q → Q) (s : List (List A × List A × Bool)) :
      (∑ q,cost M s q (d q))=s.countP (bad M d) := by
    induction s with
    | nil => simp [cost]
    | cons x s ih =>
      have per (q : Q) : cost M (x::s) q (d q)=cost M s q (d q)+
          (if q=M.eval x.1 then (bad M d x).toNat else 0) := by
        by_cases h : q=M.eval x.1
        · subst q
          cases v : decide (M.evalFrom (d (M.eval x.1)) x.2.1 ∈ M.accept) <;>
            cases w : x.2.2 <;> simp [cost,bad,v,w]
        · simp [cost,h,Ne.symm h]
      simp only [per,sum_add_distrib,ih,List.countP_cons]; simp; cases bad M d x <;> simp
  have coeff (k) : (inventory M xs).coeff k=
      (univ.filter (fun d : Q → Q => xs.countP (bad M d)=k)).card := by
    unfold inventory; rw [Fintype.prod_sum]; simp only [prod_pow_eq_pow_sum,total,finsetSum_coeff]
    simp only [coeff_X_pow,eq_comm (a:=k),sum_boole,Nat.cast_id]
  have zero : (inventory M xs).coeff 0=∏ q : Q,(univ.filter (fun r => cost M xs q r=0)).card := by
    change Polynomial.constantCoeff (inventory M xs)=_
    simp [inventory,map_prod,map_sum,eq_comm]
  refine ⟨coeff,zero,?_⟩
  constructor
  · rintro ⟨d,ok⟩ q; refine ⟨d q,?_⟩; rw [←total] at ok
    exact (sum_eq_zero_iff.mp ok) q (mem_univ _)
  · intro h; choose d hd using h; exact ⟨d,by rw [←total]; simp [hd]⟩

end MarkerFit
