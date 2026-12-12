/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Vector
import Mathlib.Tactic

/-! # Input journals partitioned by the departure state of a DFA -/

@[expose] public section
namespace DepartureLog

/-- **A departure journal lists in order the input letters consumed at each state.**
The row label is the state before the letter is read. Repeated equal letters remain
separate entries, and the starting state is part of the interpretation of the journal.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
deterministic runs. Defined here. -/
def journal {A Q : Type*} [DecidableEq Q] (M : DFA A Q) (q : Q) : List A → Q → List A
  | [],_ => [] | a::s,i => if i=q then a::journal M (M.step q a) s i else journal M (M.step q a) s i

/-- **Greedy replay reads a prescribed number of letters from the current states' queues.**
If a required row is empty the replay fails. On success it returns the emitted word and
all unused row suffixes; it need not exhaust rows at states no longer reachable.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives the
DFA transition rule. Defined here. -/
def replay {A Q : Type*} [DecidableEq Q] (M : DFA A Q) :
    Nat → Q → (Q → List A) → Option (List A × (Q → List A))
  | 0,_,J => some ([],J)
  | n+1,q,J => match J q with
    | [] => none
    | a::l => (replay M n (M.step q a) (Function.update J q l)).map (fun (w,T) => (a::w,T))

/-- **Replay emits a specified prefix exactly for rowwise extensions of its departure journal.**
Fix the start, prefix, and lengths of all stored rows. If any row is too short then no
table emits the prefix. Otherwise its row suffixes can be selected independently, giving
a product of powers of the alphabet size. The suffixes are counted even when they will
never be visited by this run. Empty alphabets and zero-length rows are included.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
DFA word evaluation. Proved here. -/
theorem fibers {A Q : Type*} [Fintype A] [Fintype Q] [DecidableEq Q] (M : DFA A Q) (q : Q)
    (w : List A) (cap : Q → Nat) :
    let H := journal M q w
    (∀ J T,replay M w.length q J=some (w,T) ↔ ∀ i,J i=H i++T i) ∧
    Nat.card {J : Q → List A // (∀ i,(J i).length=cap i) ∧ ∃ T,replay M w.length q J=some (w,T)}=
      if ∀ i,(H i).length≤cap i then ∏ i : Q,Fintype.card A^(cap i-(H i).length) else 0 := by
  classical
  have law (s : List A) (p : Q) (J T : Q → List A) : replay M s.length p J=some (s,T) ↔
      ∀ i,J i=journal M p s i++T i := by
    induction s generalizing p J with
    | nil => simp [replay,journal,funext_iff]
    | cons a s ih =>
      cases z : J p with
      | nil =>
        have fail : ¬∀ i,J i=journal M p (a::s) i++T i := fun h => by
          have e := h p; simp [journal,z] at e
        simp [replay,z,fail]
      | cons b l =>
        constructor
        · intro e; simp only [List.length_cons,replay,z,Option.map_eq_some_iff] at e
          obtain ⟨⟨u,R⟩,run,e⟩ := e; obtain ⟨first,rfl⟩ := Prod.mk.inj e
          obtain ⟨rfl,rfl⟩ := List.cons.inj first; have h := (ih _ _).1 run
          intro i; by_cases eq : i=p
          · subst i; simp [journal,z]; simpa using h p
          · simpa [journal,eq] using h i
        · intro h; have head : b=a ∧ l=journal M (M.step p a) s p++T p := by
            simpa [z,journal] using h p
          obtain ⟨rfl,same⟩ := head
          have t : replay M s.length (M.step p b) (Function.update J p l)=some (s,T) := by
            apply (ih _ _).2; intro i; by_cases eq : i=p
            · subst i; simpa using same
            · simpa [journal,eq] using h i
          simp [replay,z,t]
  intro H; refine ⟨law w q,?_⟩
  let X := {J : Q → List A // (∀ i,(J i).length=cap i) ∧ ∃ T,replay M w.length q J=some (w,T)}
  have prop (J : X) (i : Q) : J.val i=H i++(J.val i).drop (H i).length := by
    obtain ⟨T,e⟩ := J.property.2; rw [(law w q _ _).1 e i]; simp [H]
  split_ifs with room
  · let iso : X ≃ ((i : Q) → List.Vector A (cap i-(H i).length)) := {
      toFun := fun J i => ⟨(J.val i).drop (H i).length,by simp [J.property.1]⟩
      invFun := fun R => ⟨fun i => H i++(R i).val,by
        constructor
        · intro i; rw [List.length_append,(R i).property]; have := room i; omega
        · exact ⟨fun i => (R i).val,(law w q ..).2 (fun _ => rfl)⟩⟩
      left_inv := by intro J; apply Subtype.ext; funext i; exact (prop J i).symm
      right_inv := by intro R; funext i; apply Subtype.ext; simp }
    rw [Nat.card_congr iso,Nat.card_pi]; apply Finset.prod_congr rfl; intro i _
    rw [Nat.card_congr (Equiv.vectorEquivFin A _),Nat.card_eq_fintype_card,Fintype.card_fun,
      Fintype.card_fin]
  · have : IsEmpty X := ⟨fun J => room (fun i => by
        have h := congrArg List.length (prop J i)
        rw [List.length_append,J.property.1] at h; omega)⟩
    exact Nat.card_of_isEmpty

end DepartureLog
