/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Canonical actions of fixed binary register traces -/

@[expose] public section
namespace RegisterSignature

/-- **Run a fixed word of halve and append-bit register operations.**
None discards the least significant bit and some appends its bit at that end. The exercise's
`nop` instruction, which leaves the register unchanged, is not represented. There is no
branching on the intermediate values.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 5, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These are the three
nonidentity register operations of the exercise. -/
def run (w : List (Option Bool)) (x : Nat) :=
  w.foldl (fun n op => match op with | none => n/2 | some b => 2*n+b.toNat) x

/-- **Append all bits of a low-bit-first suffix to a natural register value.**
Width is part of the suffix: appending false and appending nothing need not have the same
effect even when both produce zero from initial value zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 5, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This interprets the
suffix of uncancelled shift instructions. -/
def put : List Bool → Nat → Nat
  | [],x => x | b::s,x => 2*put s x+b.toNat

private def tick : Nat × List Bool → Option Bool → Nat × List Bool
  | (p,s),some b => (p,b::s)
  | (p,[]),none => (p+1,[]) | (p,_::s),none => (p,s)

/-- **Collect unmatched halvings and the low-order bits not cancelled by a later halving.**
Processing one additional operation either prepends a bit or consumes the current low
bit; only an empty suffix causes the number of discarded input bits to increase.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 5, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This symbolic
execution applies to one fixed sequence of register updates. -/
@[no_expose] def signature (w : List (Option Bool)) := w.foldl tick (0,[])

/-- **Equal register actions on every natural input are equivalent to equal signatures.**
The result of a trace is its surviving suffix appended to the input after division by
$2^p$. The test is extensional, not just an agreement test on one chosen initial register.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 5, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise gives
the machine model. The classification of fixed trace actions and separation of all different
signatures are proved here. -/
theorem canonical (w v : List (Option Bool)) :
    (∀ x, run w x=put (signature w).2 (x/2^(signature w).1)) ∧
    ((∀ x, run w x=run v x) ↔ signature w=signature v) := by
  let ev (q : Nat × List Bool) (x : Nat) := put q.2 (x/2^q.1)
  have act (u : List (Option Bool)) (q : Nat × List Bool) (x : Nat) :
      run u (ev q x)=ev (u.foldl tick q) x := by
    induction u generalizing q with
    | nil => rfl
    | cons op u ih =>
      obtain ⟨p,s⟩ := q; cases op with
      | some b => exact ih (p,b::s)
      | none => cases s with
        | nil => simpa [run,ev,tick,put,pow_succ,Nat.div_div_eq_div_mul] using ih (p+1,[])
        | cons b s =>
          have halve (z : Nat) : (2*z+b.toNat)/2=z := by cases b <;> simp; omega
          simpa [ev,tick,put,run,halve] using ih (p,s)
  have law (u : List (Option Bool)) (x : Nat) : run u x=ev (signature u) x := by
    simpa [ev,put,signature] using act u (0,[]) x
  have linear (s : List Bool) (x : Nat) : put s x=put s 0+2^s.length*x := by
    induction s with
    | nil => simp [put]
    | cons b s ih => simp [put,ih,pow_succ]; ring
  have unique (s t : List Bool) (l : s.length=t.length) (d : put s 0=put t 0) : s=t := by
    induction s generalizing t with
    | nil => simpa using l.symm
    | cons b s ih => cases t with
      | nil => simp at l
      | cons a t => cases a <;> cases b <;> simp [put] at d ⊢ <;> grind
  refine ⟨law w,?_⟩; constructor
  · intro h; generalize e : signature w=sw; generalize f : signature v=sv
    obtain ⟨p,s⟩ := sw; obtain ⟨r,t⟩ := sv
    have eq (x) := h x; simp only [law,e,f,ev] at eq
    have z : put s 0=put t 0 := by simpa using eq 0
    -- The least positive input at which the result differs from its value at zero is `2^p`;
    -- the height of that jump determines the suffix width.
    have le (p r : Nat) (s t : List Bool) (hz : put s 0=put t 0)
        (ag : ∀ x : Nat, put s (x/2^p)=put t (x/2^r)) : r≤p := by
      by_contra! lt; have hp : 0<2^p := by positivity
      have small : 2^p<2^r := Nat.pow_lt_pow_right (by decide) lt
      have h := ag (2^p); rw [Nat.div_self hp,Nat.div_eq_of_lt small,linear] at h
      have pos : 0<2^s.length := by positivity
      omega
    have pr := le p r s t z eq; have rp := le r p t s z.symm (fun x => (eq x).symm)
    have same : p=r := by omega
    subst r; have jump : put s 1=put t 1 := by
      simpa only [Nat.div_self (by positivity : 0<2^p)] using eq (2^p)
    rw [linear,linear t] at jump
    have lengths : s.length=t.length := by
      apply Nat.pow_right_injective (by decide : 2≤2); change 2^s.length=2^t.length
      simp only [Nat.mul_one] at jump; omega
    exact Prod.ext rfl (unique s t lengths z)
  · intro h x; rw [law,law,h]

end RegisterSignature
