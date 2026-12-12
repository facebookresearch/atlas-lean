/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.PDA.Basic

/-! # Matching an undelimited reversal by a silent midpoint guess -/

@[expose] public section

namespace MirrorGuess

open Cslib.Automata

/-- **Push the prefix, guess the midpoint, then match the stack in reverse order.**
On a binary input the first state consumes and pushes bits. At any boundary it may switch
silently to the second state, retaining the stack. The second state consumes a bit only when
it equals the stored top bit, which is then popped. At the bottom marker it can empty the
stack silently. Acceptance requires both empty input and empty stack. There is neither a
separator nor a distinguished middle letter.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.8.2, second example, p. 129, describes the two-state pushdown construction
for a word followed by its reversal. The explicit bottom marker and silent transition encode
the guessed boundary in the native empty-stack model. -/
def machine : PDA Bool Bool (Option Bool) where
  start := false
  startStack := none
  step q c g := match q, c, g with
    | false, some a, t => {(false,[some a,t])}
    | false, none, t => {(true,[t])}
    | true, some a, some b => if a = b then {(true,[])} else ∅
    | true, none, none => {(true,[])}
    | _, _, _ => ∅

private abbrev C := PDA.Config Bool Bool (Option Bool)
private def live (q : Bool) (s w : List Bool) : C := ⟨q,w,s.map some ++ [none]⟩
private def stop (w : List Bool) : C := ⟨true,w,[]⟩

private theorem pushOne (s w : List Bool) (a : Bool) :
    machine.Step (live false s (a::w)) (live false (a::s) w) := by
  have go (t : Option Bool) (r : List (Option Bool)) :
      machine.Step ⟨false,a::w,t::r⟩ ⟨false,w,some a::t::r⟩ :=
    PDA.Step.consume (q := false) (a := a) (γ := t) (pushed := [some a,t])
      (Finset.mem_singleton_self _)
  cases s <;> exact go _ _

private theorem guessOne (s w : List Bool) : machine.Step (live false s w) (live true s w) := by
  have go (t : Option Bool) (r : List (Option Bool)) :
      machine.Step ⟨false,w,t::r⟩ ⟨true,w,t::r⟩ :=
    PDA.Step.epsilon (q := false) (γ := t) (pushed := [t]) (Finset.mem_singleton_self _)
  cases s <;> exact go _ _

private theorem popOne (a : Bool) (s w : List Bool) :
    machine.Step (live true (a::s) (a::w)) (live true s w) := by
  apply PDA.Step.consume (pushed := [])
  simp [machine]

private theorem finish (w : List Bool) : machine.Step (live true [] w) (stop w) :=
  PDA.Step.epsilon (M := machine) (q := true) (q' := true) (γ := none) (pushed := [])
    (Finset.mem_singleton_self _)

private theorem pushMany (p w s : List Bool) :
    machine.Derives (live false s (p++w)) (live false (p.reverse++s) w) := by
  induction p generalizing s with
  | nil => simp only [List.nil_append,List.reverse_nil]; rfl
  | cons a p ih =>
    simpa [List.reverse_cons,List.append_assoc] using (ih (a::s)).head (pushOne s (p++w) a)

private theorem popMany (v w s : List Bool) :
    machine.Derives (live true (v++s) (v++w)) (live true s w) := by
  induction v with
  | nil => rfl
  | cons a v ih => exact ih.head (popOne a _ _)

private inductive Record (input : List Bool) : C → Prop where
  | pushing (p w : List Bool) (hi : input = p++w) : Record input (live false p.reverse w)
  | comparing (p z s w : List Bool) (hi : input = p++z++w) (hs : p.reverse = z++s) :
      Record input (live true s w)
  | stopped (p w : List Bool) (hi : input = p++p.reverse++w) : Record input (stop w)

private theorem push_out_aux (t : Option Bool) (u : List (Option Bool)) (w : List Bool) {c : C}
    (h : machine.Step ⟨false, w, t :: u⟩ c) :
    c = ⟨true,w,t::u⟩ ∨ ∃ a v, w = a::v ∧ c = ⟨false,v,some a::t::u⟩ := by
  cases h with
  | epsilon h => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp h); exact Or.inl rfl
  | consume h =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp h)
    exact Or.inr ⟨_,_,rfl,rfl⟩

private theorem push_out (s w : List Bool) {c : C} (h : machine.Step (live false s w) c) :
    c = live true s w ∨ ∃ a v, w = a::v ∧ c = live false (a::s) v := by
  cases s <;> exact push_out_aux _ _ _ h

private theorem pop_out (s w : List Bool) {c : C} (h : machine.Step (live true s w) c) :
    (s = [] ∧ c = stop w) ∨ ∃ a v u, s = a::u ∧ w = a::v ∧ c = live true u v := by
  cases s with
  | nil =>
    cases h with
    | epsilon h =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp h)
      exact Or.inl ⟨rfl,rfl⟩
    | consume h => contradiction
  | cons a s =>
    cases h with
    | epsilon h => contradiction
    | consume h =>
      simp only [machine] at h
      split at h
      · rename_i he; subst he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp h)
        exact Or.inr ⟨_,_,_,rfl,rfl,rfl⟩
      · contradiction

private theorem record_closed {input : List Bool} {c d : C} (hc : Record input c)
    (hd : machine.Step c d) : Record input d := by
  cases hc with
  | pushing p w hi =>
    rcases push_out _ _ hd with rfl | ⟨a,v,rfl,rfl⟩
    · exact .comparing p [] p.reverse w (by simpa using hi) rfl
    · simpa using Record.pushing (input := input) (p++[a]) v (by simpa [List.append_assoc] using hi)
  | comparing p z s w hi hs =>
    rcases pop_out _ _ hd with ⟨rfl,rfl⟩ | ⟨a,v,u,rfl,rfl,rfl⟩
    · exact .stopped p w (by simpa [hs] using hi)
    · exact .comparing p (z++[a]) u v (by simpa [List.append_assoc] using hi)
        (by simpa [List.append_assoc] using hs)
  | stopped => cases hd

private theorem record_run (input : List Bool) {c : C}
    (h : machine.Derives (machine.initConfig input) c) :
    Record input c := by
  induction h with
  | refl => exact .pushing [] input rfl
  | tail _ hd ih => exact record_closed ih hd

/-- **Complete reachability description on the comparison side of the guess.**
A live comparison configuration with unread suffix $w$ and saved stack $s$ (top first, with
its bottom marker still present) is reachable on input $x$ exactly if $x=pzw$ and
$\operatorname{reverse}(p)=zs$. Thus $p$ was pushed, the guess consumed no input, and $z$
has already matched. Even matching the entire saved prefix does not force the unread suffix
to be empty: exhausting the stack too soon is not acceptance.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.8.2, p. 129, gives the push, guess and match phases for two binary letters.
The exact intermediate-configuration criterion is proved here for that construction. -/
theorem compare_reachable (x s w : List Bool) :
    machine.Derives (machine.initConfig x) ⟨true,w,s.map some ++ [none]⟩ ↔
    ∃ p z, x = p ++ z ++ w ∧ p.reverse = z ++ s := by
  constructor
  · intro h
    have hh := record_run _ h
    generalize he : (⟨true,w,s.map some ++ [none]⟩ : C) = c at hh
    cases hh with
    | pushing => simp [live] at he
    | stopped => simp [stop] at he
    | comparing p z s' w' hi hs =>
      have hst := congrArg PDA.Config.stack he
      have hin := congrArg PDA.Config.input he
      change w = w' at hin
      change s.map some ++ [none] = s'.map some ++ [none] at hst
      have heq := (List.map_inj_right (fun _ _ => Option.some.inj)).mp
        (List.append_cancel_right hst)
      subst w'; subst s'; exact ⟨p,z,hi,hs⟩
  · rintro ⟨p,z,rfl,hs⟩
    have hp := pushMany p (z++w) []
    simp only [List.append_nil] at hp
    have hg := hp.tail (guessOne _ _)
    rw [hs] at hg
    simpa [live,List.append_assoc,PDA.initConfig,machine] using hg.trans (popMany z w s)

/-- **The silent midpoint machine accepts exactly the even mirrored words.**
Acceptance is equivalent to the input having the form $p\,\operatorname{reverse}(p)$.
There is exactly one possible pushed prefix for an accepting guess. Its length is half the
input length. The guessed boundary may be at the start, so the empty word is accepted. For a
nonempty alphabet this is not a recognizer for all odd-length palindromes.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.8.2, second example, p. 129, constructs the nondeterministic pushdown
recognizer for the even mirrored language, separately from the displayed grammar. Uniqueness
of the accepting boundary is made explicit here. -/
theorem accepts_iff (x : List Bool) : x ∈ machine.accepts ↔ ∃! p, x = p ++ p.reverse := by
  constructor
  · rintro ⟨q,h⟩
    have hh := record_run _ h
    generalize he : (⟨q,[],[]⟩ : C) = c at hh
    cases hh with
    | pushing p w _ => have hs := congrArg PDA.Config.stack he; simp [live] at hs
    | comparing p z s w _ _ => have hs := congrArg PDA.Config.stack he; simp [live] at hs
    | stopped p w hi =>
      have hw := congrArg PDA.Config.input he
      change [] = w at hw
      subst w; simp only [List.append_nil] at hi
      refine ⟨p,hi,fun t ht => ?_⟩
      have hl := congrArg List.length (ht.symm.trans hi)
      simp only [List.length_append,List.length_reverse] at hl
      exact List.append_inj_left (ht.symm.trans hi) (by omega)
  · rintro ⟨p,rfl,_⟩
    refine ⟨true,?_⟩
    have hh := (compare_reachable (p++p.reverse) [] []).mpr ⟨p,p.reverse,by simp,by simp⟩
    exact hh.tail (finish [])

end MirrorGuess
