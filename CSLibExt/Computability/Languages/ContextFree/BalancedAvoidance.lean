/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import CSLibExt.Computability.Automata.VisiblyPushdown
public import CSLibExt.Computability.Languages.ContextFree.InterRegular
import Mathlib.Tactic

/-! # Balanced words avoiding two forbidden factors -/

@[expose] public section

namespace BalancedAvoidance

private def forbidden : List (List Bool) := [[false,true,true,false],[true,true,false,false]]
private def pref (u v : List Bool) := u.isPrefixOf v
private def hits : List Bool → Bool
  | [] => false
  | b :: w => (forbidden.any (fun p => pref p (b :: w))) || hits w

private theorem hit_iff : ∀ w : List Bool, hits w = true ↔
    ∃ a p s, p ∈ forbidden ∧ w = a ++ p ++ s
  | [] => by simp [hits,forbidden]
  | x :: w => by
    rw [hits,Bool.or_eq_true,hit_iff w,List.any_eq_true]
    constructor
    · rintro (⟨p,hp,h⟩ | ⟨a,p,b,hp,e⟩)
      · obtain ⟨s,hs⟩ := List.isPrefixOf_iff_prefix.mp h
        exact ⟨[],p,s,hp,hs.symm⟩
      · exact ⟨x :: a,p,b,hp,by simp [e]⟩
    · rintro ⟨a,p,b,hp,e⟩
      cases a with
      | nil => exact Or.inl ⟨p,hp,List.isPrefixOf_iff_prefix.mpr ⟨b,e.symm⟩⟩
      | cons y a => exact Or.inr ⟨a,p,b,hp,(List.cons.inj e).2⟩

-- The live prefixes are a, ab, abb, b, bb, bba. State 0 is the empty start, 7 means hit.
/-- **A prefix monitor for two forbidden binary factors.**
The initial state rejects the empty word. States one through six record the longest live
prefix suffix in the order a, ab, abb, b, bb, bba. State seven records a forbidden occurrence
and can never leave. All live states except the empty start accept.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 3.7, pp. 134–135,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The transition table
is supplied here for the exercise's two forbidden factors. -/
def monitor : DFA Bool (Fin 8) where
  start := 0
  accept := {q | q ≠ 0 ∧ q ≠ 7}
  step q b := match q.val with
    | 0 => if b then 4 else 1
    | 1 => if b then 2 else 1
    | 2 => if b then 3 else 1
    | 3 => if b then 5 else 7
    | 4 => if b then 5 else 1
    | 5 => if b then 5 else 6
    | 6 => if b then 2 else 7
    | _ => 7

private def extra (q : Fin 8) (w : List Bool) : Bool := match q.val with
  | 0 => false
  | 1 => pref [true,true,false] w
  | 2 => pref [true,false] w || pref [true,false,false] w
  | 3 => pref [false] w || pref [false,false] w || pref [true,false,false] w
  | 4 => pref [true,false,false] w
  | 5 => pref [false,false] w || pref [true,false,false] w
  | 6 => pref [false] w || pref [true,true,false] w
  | _ => true

private def rejects (q : Fin 8) (w : List Bool) :=
  (q == 0 && w.isEmpty) || extra q w || hits w

private theorem transition (q : Fin 8) (b : Bool) (w : List Bool) :
    rejects q (b :: w) = rejects (monitor.step q b) w := by
  fin_cases q <;> cases b <;> simp [rejects,extra,monitor,hits,forbidden,pref,List.isPrefixOf] <;>
    grind

private theorem replay (q : Fin 8) (w : List Bool) : monitor.evalFrom q w ∈ monitor.accept ↔
    rejects q w = false := by
  induction w generalizing q with
  | nil => change (q ≠ 0 ∧ q ≠ 7) ↔ _; fin_cases q <;> decide
  | cons b w ih => rw [DFA.evalFrom_cons,ih,transition]

/-- **Equal letter counts with both forbidden factors excluded form a context-free language.**
Over two letters a and b, require a nonempty word, equally many copies of each letter, and
no contiguous abba or bbaa. Repetitions and overlaps of the factors are tested at every
position. Here false denotes a and true denotes b.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 3.7, pp. 134–135,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text asks for
this conclusion via regular intersection; the proof is given here. -/
theorem context_free : Language.IsContextFree
    ({w : List Bool | w ≠ [] ∧ w.count false = w.count true ∧
    ∀ a p s, p ∈ [[false,true,true,false],[true,true,false,false]] → w ≠ a ++ p ++ s} :
      Language Bool) := by
  have h := Cslib.Language.IsContextFree.inf_dfa_accepts
    Cslib.Automata.VisiblyPushdown.equalLetterCounts_isContextFree monitor
  apply Eq.mpr (congrArg Language.IsContextFree ?_) h
  ext w
  change (_ ∧ _ ∧ _) ↔ w.count false = w.count true ∧ monitor.evalFrom 0 w ∈ monitor.accept
  rw [replay]
  have test : rejects 0 w = false ↔ w ≠ [] ∧ ¬ ∃ a p s, p ∈ forbidden ∧ w = a ++ p ++ s := by
    rw [←hit_iff]
    cases w with
    | nil => decide
    | cons x xs => change (false || false || hits (x :: xs)) = false ↔ _
                   cases e : hits (x :: xs) <;> simp
  rw [test]
  constructor
  · rintro ⟨ne,eq,no⟩; exact ⟨eq,ne,fun ⟨a,p,s,h,e⟩ => no a p s h e⟩
  · rintro ⟨eq,ne,no⟩; exact ⟨ne,eq,fun a p s h e => no ⟨a,p,s,h,e⟩⟩

end BalancedAvoidance
