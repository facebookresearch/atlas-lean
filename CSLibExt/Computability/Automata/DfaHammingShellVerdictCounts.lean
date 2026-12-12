/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # A DFA census at fixed binary substitution distance -/

@[expose] public section
namespace ShellVerdict

/-- **Generate the words at a prescribed number of flips from a binary center.**
At the first site, keep its bit or spend one substitution to complement it. A zero
budget permits only the center itself, even when the center is empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
finite-state transition semantics, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This groups
perturbations of a DFA input by the positions on which they differ. -/
def sphere : List Bool → Nat → List (List Bool)
  | w,0 => [w] | [],_+1 => []
  | a::w,k+1 => (sphere w (k+1)).map (a::·) ++ (sphere w k).map ((!a)::·)

/-- **Evaluate a shell by carrying the DFA state through its two possible transitions.**
With no substitutions left, use ordinary evaluation from the current state. Positive
budgets sum disjoint cases, without constructing the list of perturbed inputs.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
finite-state transition semantics, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This extends
deterministic input processing to counting accepted substitutions. -/
def tally {Q : Type*} (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] : List Bool → Nat → Q → Nat
  | w,0,q => (decide (M.evalFrom q w ∈ M.accept)).toNat | [],_+1,_ => 0
  | a::w,k+1,q => tally M w (k+1) (M.step q a)+tally M w k (M.step q (!a))

/-- **The count is exact on each shell, and the shell has binomial size without duplicates.**
An input belongs to the shell exactly when its length matches and the number of unequal
zipped bit pairs is the prescribed budget. Hence subtracting the computed acceptance
count from the binomial coefficient counts the rejecting words of that same distance.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
finite-state transition semantics, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
the transition and acceptance test. The distance-conditioned counts for arbitrary centers are
derived here. -/
theorem census {Q : Type*} (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] (w : List Bool)
    (k : Nat) (q : Q) :
    let xs := sphere w k
    xs.Nodup ∧ xs.length=w.length.choose k ∧
    (∀ v, v ∈ xs ↔ v.length=w.length ∧ (w.zip v).countP (fun p => p.1!=p.2)=k) ∧
    tally M w k q=(xs.filter (fun v => decide (M.evalFrom q v ∈ M.accept))).length := by
  dsimp only
  have zero (s v : List Bool) : v=s ↔ v.length=s.length ∧
      (s.zip v).countP (fun p => p.1!=p.2)=0 := by
    induction s generalizing v with
    | nil => simp
    | cons a s ih => cases v with
      | nil => simp
      | cons b v => cases a <;> cases b <;> simp [List.zip,ih]
  induction w generalizing k q with
  | nil => cases k <;> by_cases acc : q ∈ M.accept <;> simp [sphere,tally,acc]
  | cons a w ih => cases k with
    | zero => simp [sphere,tally,zero,List.filter_cons]; grind
    | succ k =>
      obtain ⟨dn,sz,mem,ct⟩ := ih (k+1) (M.step q a)
      obtain ⟨en,ez,jem,jct⟩ := ih k (M.step q (!a))
      refine ⟨?_,?_,?_,?_⟩
      · cases a <;> simp [sphere,List.nodup_append,List.Nodup.map List.cons_injective,dn,en]
      · simp [sphere,sz,ez,Nat.choose_succ_succ,Nat.add_comm]
      · intro v; cases v with
        | nil => simp [sphere]
        | cons b v => cases a <;> cases b <;> simp_all [sphere,List.zip]
      · simp [tally,sphere,List.filter_map,Function.comp_def,DFA.evalFrom_cons,ct,jct]; rfl

end ShellVerdict
