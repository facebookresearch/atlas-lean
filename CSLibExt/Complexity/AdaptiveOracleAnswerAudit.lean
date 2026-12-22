/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import CSLibExt.Complexity.BooleanFunctions.OSSS
import Mathlib.Tactic

/-! # A local audit of an adaptive existential-oracle transcript -/

@[expose] public section
namespace OracleAudit

open StatMech.OSSS

/-- **Replay a proposed tape of optional witnesses, returning the list of negative queries.**
A present witness must certify the current query, and follows the positive branch (the
first subtree of a node). An absent witness proposes a negative answer, records that query
and follows the second subtree.
Reject on a false leaf, an invalid positive certificate, or an arity mismatch at either end.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §5.5, proof of Theorem 5.15, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This gathers the universally checked
obligations from one adaptive accepting path. -/
def replay {Q W : Type*} (verify : Q → W → Bool) :
    DecisionTree Q → List (Option W) → Option (List Q)
  | .leaf b,[] => if b then some [] else none
  | .leaf _,_::_ | .node ..,[] => none
  | .node q _ l,none::ws => (replay verify l ws).map (q::·)
  | .node q r _,some w::ws => if verify q w then replay verify r ws else none

/-- **One universal query-position challenge suffices to validate every negative answer.**
Assume that, for every query, the oracle answers yes if and only if some witness passes the
verifier on that query. Then the decision tree, evaluated on the oracle's answers, accepts if
and only if some tape of optional witnesses replays to a list of negative queries such that
no witness passes the verifier on any query of that list. So a universal challenger need
name only one recorded query and one candidate witness.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §5.5, proof of Theorem 5.15, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses existential guesses
followed by universal checks of negative answers. The finite tree and arity-sensitive tape
checker are implemented here. -/
theorem audit {Q W : Type*} (verify : Q → W → Bool) (oracle : Q → Bool)
    (exactO : ∀ q, oracle q = true ↔ ∃ w, verify q w = true) (t : DecisionTree Q) :
    t.eval oracle=true ↔ ∃ ws bad, replay verify t ws=some bad ∧
      ∀ q ∈ bad, ∀ w, verify q w=false := by
  induction t with
  | leaf b =>
    constructor
    · intro h; change b=true at h; subst b; exact ⟨[],[],rfl,by simp⟩
    · rintro ⟨ws,bad,h,_⟩; cases ws <;> cases b <;> simp_all [DecisionTree.eval,replay]
  | node q r l ir il =>
    constructor
    · intro h; cases e : oracle q with
      | false =>
        obtain ⟨ws,b,z,ok⟩ := il.1 (by simpa [DecisionTree.eval,e] using h)
        refine ⟨none::ws,q::b,by simp [replay,z],?_⟩; intro p m w
        rcases List.mem_cons.mp m with rfl|m
        · cases g : verify p w with
          | false => rfl
          | true => have := (exactO p).2 ⟨w,g⟩; simp_all
        · exact ok _ m _
      | true =>
        obtain ⟨w,g⟩ := (exactO q).1 e
        obtain ⟨ws,b,z,ok⟩ := ir.1 (by simpa [DecisionTree.eval,e] using h)
        exact ⟨some w::ws,b,by simp [replay,g,z],ok⟩
    · rintro ⟨ws,b,z,ok⟩; cases ws with
      | nil => simp [replay] at z
      | cons a ws => cases a with
        | none =>
          cases g : replay verify l ws with
          | none => simp [replay,g] at z
          | some bs =>
            simp only [replay,g,Option.map_some,Option.some.injEq] at z; subst b
            have eq : oracle q=false := by
              cases h : oracle q with
              | false => rfl
              | true => obtain ⟨w,hw⟩ := (exactO q).1 h; have := ok q (by simp) w; simp_all
            simpa [DecisionTree.eval,eq] using il.2 ⟨ws,bs,g,fun p m w => ok p (by simp [m]) w⟩
        | some w =>
          cases h : verify q w with
          | false => simp [replay,h] at z
          | true => have e := (exactO q).2 ⟨w,h⟩
                    simpa [DecisionTree.eval,e] using ir.2 ⟨ws,b,by simpa [replay,h] using z,ok⟩

end OracleAudit
