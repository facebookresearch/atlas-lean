/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-! # Exact-size positional certificates for a deterministic word verdict -/

@[expose] public section
namespace MaskCert
open Finset

/-- **A completion has the reference length and agrees at all revealed positions.**
A true mask bit reveals that position; false allows either letter. All three lists end
together. Masking does not remove positions from the input.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word evaluation, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
deterministic word processing. Defined here. -/
def Fits : List Bool → List Bool → List Bool → Prop
  | [],[],[] => True | a::s,b::m,c::w => (b=true → c=a) ∧ Fits s m w | _,_,_ => False

/-- **A symbol sends a possible-state set to its image under the DFA transition.**
For a hidden symbol the two such images are combined by set union.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word evaluation, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
letter transitions. Defined here. -/
def step {Q : Type*} [DecidableEq Q] (M : DFA Bool Q) (S : Finset Q) (a : Bool) :=
  S.image (fun q => M.step q a)

/-- **The certificate family contains the masks forcing acceptance from every possible state.**
It is defined even for an empty initial state set, which imposes no constraints. Forcing
rejection is the same construction with the complementary set of accepting states.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word evaluation, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
deterministic acceptance. Defined here. -/
def masks {Q : Type*} [DecidableEq Q] (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] :
    List Bool → Finset Q → Finset (List Bool)
  | [],S => if ∀ q ∈ S,q ∈ M.accept then {[]} else ∅
  | a::s,S => ((masks M s (step M S false ∪ step M S true)).image (false::·)) ∪
      ((masks M s (step M S a)).image (true::·))

/-- **The count branches on revealing or hiding a position and tracks remaining reveal size.**
Only the revealed branch consumes one unit of the specified size. Equal successor sets
from the two branches still correspond to different first mask bits.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word evaluation, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the DFA model. Defined here. -/
def ways {Q : Type*} [DecidableEq Q] (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] :
    List Bool → Finset Q → Nat → Nat
  | [],S,k => if k=0 ∧ ∀ q ∈ S,q ∈ M.accept then 1 else 0
  | a::s,S,k => ways M s (step M S false ∪ step M S true) k+
      match k with | 0 => 0 | n+1 => ways M s (step M S a) n

/-- **Every counted mask forces acceptance on all completions and is counted once at its size.**
The size is the number of revealed positions, not the number of possible words or states.
A mask of the wrong length is never a member, including when no initial state is possible.
Taking the singleton initial state gives the certificate counts for the ordinary DFA verdict.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word evaluation, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
DFA word evaluation. Proved here. -/
theorem census {Q : Type*} [DecidableEq Q] (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)]
    (s : List Bool) (S : Finset Q) :
    (∀ m,m ∈ masks M s S ↔ m.length=s.length ∧
      ∀ q ∈ S,∀ w,Fits s m w → M.evalFrom q w ∈ M.accept) ∧
    ∀ k, ((masks M s S).filter (fun m => m.count true=k)).card=ways M s S k := by
  induction s generalizing S with
  | nil =>
    have f (w : List Bool) : Fits [] [] w ↔ w=[] := by cases w <;> simp [Fits]
    constructor
    · intro m; cases m with
      | nil =>
        rw [masks]; split_ifs with yes
        · simpa [f] using yes
        · simp [f,yes]
      | cons b m => rw [masks]; split <;> simp
    · intro k; rw [masks,ways]; split_ifs <;> simp_all [Finset.filter_singleton,eq_comm]
  | cons a s ih =>
    let U := step M S false ∪ step M S true; let V := step M S a
    let L := masks M s U; let R := masks M s V
    have memU (q : Q) : q ∈ U ↔ ∃ c : Bool,∃ p ∈ S,M.step p c=q := by
      simp [U,step,Bool.exists_bool]
    have memV (q : Q) : q ∈ V ↔ ∃ p ∈ S,M.step p a=q := by simp [V,step]
    constructor
    · intro m; cases m with
      | nil => simp [masks]
      | cons b m => cases b with
        | false =>
          have key : false::m ∈ masks M (a::s) S ↔ m ∈ masks M s U := by simp [masks,U]
          rw [key,(ih U).1]; simp only [List.length_cons,Nat.add_right_cancel_iff]
          apply and_congr_right; intro _; constructor
          · intro h q qs w ok; cases w with
            | nil => contradiction
            | cons c w => exact h _ ((memU _).2 ⟨c,q,qs,rfl⟩) w ok.2
          · intro h q qs w ok; obtain ⟨c,p,hp,rfl⟩ := (memU q).1 qs
            exact h _ hp (c::w) ⟨by simp,ok⟩
        | true =>
          have key : true::m ∈ masks M (a::s) S ↔ m ∈ masks M s V := by simp [masks,V]
          rw [key,(ih V).1]; simp only [List.length_cons,Nat.add_right_cancel_iff]
          apply and_congr_right; intro _; constructor
          · intro h q qs w ok; cases w with
            | nil => contradiction
            | cons c w => have e := ok.1 rfl; subst c; exact h _ ((memV _).2 ⟨q,qs,rfl⟩) w ok.2
          · intro h q qs w ok; obtain ⟨p,hp,rfl⟩ := (memV q).1 qs
            exact h _ hp (a::w) ⟨fun _ => rfl,ok⟩
    · intro k
      have dis (l r : Finset (List Bool)) : Disjoint (l.image (false::·)) (r.image (true::·)) := by
        apply disjoint_left.mpr; simp
      cases k with
      | zero =>
        have e : ((masks M (a::s) S).filter (fun m => m.count true=0))=
            (L.filter (fun m => m.count true=0)).image (false::·) := by
          ext m; cases m with | nil => simp [masks] | cons b m => cases b <;> simp [masks,L,U]
        rw [e,card_image_of_injective _ List.cons_injective]; simpa [ways,L,U] using (ih U).2 0
      | succ k =>
        have e : ((masks M (a::s) S).filter (fun m => m.count true=k+1))=
            ((L.filter (fun m => m.count true=k+1)).image (false::·)) ∪
            ((R.filter (fun m => m.count true=k)).image (true::·)) := by
          ext m; cases m with | nil => simp [masks] | cons b m => cases b <;> simp [masks,L,R,U,V]
        rw [e,card_union_of_disjoint (dis ..),card_image_of_injective _ List.cons_injective,
          card_image_of_injective _ List.cons_injective,(ih U).2,(ih V).2]; rfl

end MaskCert
