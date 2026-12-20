/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Maintaining satisfied literal counts under individual assignment changes -/

@[expose] public section
namespace LiteralCensus

/-- **Count the satisfied literal occurrences in one clause.**
A literal is a variable and its required Boolean value. Repeated copies are counted
separately; a clause containing both signs is still accepted under either value.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 6, Exercise 6.8, pp. 237–238,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This supplies the
per-clause count for evaluating the CNF in the exercise. -/
def score {V : Type*} (x : V → Bool) (c : List (V × Bool)) :=
  (c.filter (fun p => x p.1 == p.2)).length

/-- **Flip one bit and update each clause counter using its two occurrence counts.**
The state is an assignment $x$ and a list of clauses $c$, each with a stored counter $n$.
Flipping $v$ replaces $x(v)$ by its negation, keeps every clause $c$, and replaces its counter
by $(n \mathbin{\dot-} a) + b$, where $a$ is the number of occurrences of the literal
$(v, x(v))$ in $c$, $b$ the number of occurrences of $(v, \lnot x(v))$, and $\dot-$ is
subtraction of natural numbers truncated at zero, applied before the addition. The stored
counter need not be correct, and then the result can differ from signed arithmetic: for
example, with $x(v)$ false, clause $[(v,\text{false}), (v,\text{true})]$ and counter $0$, the
new counter is $1$. When every counter equals the number of satisfied literal occurrences of
its clause, no truncation occurs and the counters stay exact after any sequence of flips
(`invariant`).

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 6, Exercise 6.8, pp. 237–238,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The update rule is
derived here for the book's CNF syntax. -/
def update {V : Type*} [DecidableEq V] (st : (V → Bool) × List (List (V × Bool) × Nat)) (v : V) :=
  let b := st.1 v
  (Function.update st.1 v (!b),st.2.map (fun (c,n) => (c,n-c.count (v,b)+c.count (v,!b))))

/-- **Exact clause counts survive any flip schedule, and zero crossings account for violations.**
Initialize every counter from its clause. After any list of variable flips the maintained
counts equal a full reevaluation. For a single update the new number of violated clauses
plus the number leaving zero equals the old number plus the number entering zero. Empty
clauses remain violated, and the empty conjunction has no violations.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 6, Exercise 6.8, pp. 237–238,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source defines
CNF satisfiability. This certifies evaluation at the visited assignments, not a search bound
for satisfiability. -/
theorem invariant {V : Type*} [DecidableEq V] (x : V → Bool) (cs : List (List (V × Bool)))
    (vs : List V) (v : V) :
    let init := (x,cs.map (fun c => (c,score x c)))
    let final := vs.foldl update init
    let after := (update final v).1
    final.2=cs.map (fun c => (c,score final.1 c)) ∧
    (cs.filter (fun c => score after c=0)).length+
      (cs.filter (fun c => score final.1 c=0 ∧ score after c≠0)).length =
      (cs.filter (fun c => score final.1 c=0)).length+
      (cs.filter (fun c => score final.1 c≠0 ∧ score after c=0)).length := by
  have flip (a : V → Bool) (b : V) (c : List (V × Bool)) :
      score (Function.update a b (!(a b))) c+c.count (b,a b)=score a c+c.count (b,!(a b)) ∧
      c.count (b,a b) ≤ score a c := by
    induction c with
    | nil => simp [score]
    | cons h c ih =>
      obtain ⟨j,t⟩ := h; by_cases eq : j=b
      · subst j; cases z : a b <;> cases t <;> simp [score,z] at * <;> omega
      · cases z : a j <;> cases t <;> simp [score,eq,z] at * <;> omega
  have run (s : List V) (a : V → Bool) :
      let st := s.foldl update (a,cs.map (fun c => (c,score a c)))
      st.2=cs.map (fun c => (c,score st.1 c)) := by
    induction s generalizing a with
    | nil => rfl
    | cons b s ih =>
      let next := Function.update a b (!(a b))
      have eq : update (a,cs.map (fun c => (c,score a c))) b=
          (next,cs.map (fun c => (c,score next c))) := by
        simp only [update,List.map_map,Function.comp_def,Prod.mk.injEq,true_and,next]
        apply List.map_congr_left; intro c _; congr 1; have h := flip a b c; omega
      simpa only [List.foldl_cons,eq] using ih next
  intro init final after; refine ⟨run ..,?_⟩
  have crossings (L : List (List (V × Bool))) :
      (L.filter (fun c => score after c=0)).length+
        (L.filter (fun c => score final.1 c=0 ∧ score after c≠0)).length =
        (L.filter (fun c => score final.1 c=0)).length+
        (L.filter (fun c => score final.1 c≠0 ∧ score after c=0)).length := by
    induction L with
    | nil => rfl
    | cons c L ih => by_cases z : score final.1 c=0 <;> by_cases t : score after c=0 <;>
                       simp [z,t] at ih ⊢ <;> omega
  exact crossings cs

end LiteralCensus
