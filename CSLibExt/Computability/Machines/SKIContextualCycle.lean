/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Path-directed reduction certificates for the SKI examples -/

@[expose] public section
namespace CombinatorTrace

/-- **Applicative SKI terms with inert placeholders.**
Placeholders may stand for open inputs, and no evaluation rule rewrites one. Applications
are binary and associate to the left only by convention, not by a structural equality.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, §8.9, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These constructors
give syntax for the three combinators and their applications. -/
inductive Term where | I | K | S | var (n : Nat) | app (l r : Term) deriving DecidableEq, Repr
open Term
local infixl:65 " ⋅ " => Term.app

private def root : Term → Option Term
  | .app .I x => some x
  | .app (.app .K x) _ => some x
  | .app (.app (.app .S x) y) z => some (x⋅z⋅(y⋅z))
  | _ => none

/-- **Contract the redex at exactly one designated occurrence.**
False descends to the operator and true to the operand. The empty path requests a root
contraction. An invalid path or an occurrence that is not a redex fails, rather than
silently counting a vacuous step.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, §8.9, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This checks
individual contextual applications of the three rules. -/
@[no_expose] def stepAt : List Bool → Term → Option Term
  | [],t => root t
  | false::p,.app l r => (stepAt p l).map (fun l' => l'⋅r)
  | true::p,.app l r => (stepAt p r).map (fun r' => l⋅r')
  | _::_,_ => none

/-- **Replay a finite list of redex addresses.**
Each address is relative to the current term, not to the original tree. The checker
returns a term only if every listed contraction succeeded.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, §8.9, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This turns the
displayed examples into verifiable finite traces. -/
def replay : List (List Bool) → Term → Option Term
  | [],t => some t
  | p::ps,t => (stepAt p t).bind (replay ps)

/-- **Exchange arguments in five steps and iterate a six-contraction cycle.**
For any two terms, the exchange combinator reaches the reversed application with five
specified contextual reductions. Separately, the six-step cycle on the stated closed
term can be replayed any number of times, also in the left child of an enclosing
application. This exhibits a reduction strategy, without claiming every strategy loops.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, §8.9, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
displays the two derivations; the context lifting and repetition certificates here make their
occurrence choices explicit. -/
theorem examples (x y : Term) (n : Nat) :
    let R := S⋅(K⋅(S⋅I))⋅K; let D := S⋅I⋅I; let W := S⋅(K⋅I)⋅D
    let path : List (List Bool) := [[],[false],[true],[],[false],[]]
    replay [[false],[false,false],[],[false],[true]] (R⋅x⋅y)=some (y⋅x) ∧
    path.length=6 ∧ (List.replicate n path).flatten.length=6*n ∧
    replay (List.replicate n path).flatten (D⋅W)=some (D⋅W) ∧
    replay ((List.replicate n path).flatten.map (false::·)) (D⋅W⋅x)=some (D⋅W⋅x) := by
  intro R D W path
  have append (a b : List (List Bool)) (t : Term) :
      replay (a++b) t=(replay a t).bind (replay b) := by
    induction a generalizing t with
    | nil => rfl
    | cons a l ih => simp [replay,ih,Option.bind_assoc]
  have lift (a : List (List Bool)) (t u : Term) (h : replay a t=some u) :
      replay (a.map (false::·)) (t⋅x)=some (u⋅x) := by
    induction a generalizing t with
    | nil => cases h; rfl
    | cons p a ih =>
      cases e : stepAt p t with
      | none => simp [replay,e] at h
      | some v => simp only [replay,e,Option.bind_some] at h; simpa [replay,stepAt,e] using ih v h
  have cycle : replay path (D⋅W)=some (D⋅W) := rfl
  have reps : replay (List.replicate n path).flatten (D⋅W)=some (D⋅W) := by
    induction n with | zero => rfl | succ n ih => simp [List.replicate_succ,append,cycle,ih]
  exact ⟨rfl,rfl,by simp [path,Nat.mul_comm],reps,lift _ _ _ reps⟩

end CombinatorTrace
