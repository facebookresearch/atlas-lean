/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Blackboard communication for parity of three-way majorities

Each player sees the other two words, not their own. A player sends the parity of the positions
where both visible bits are one. Thus a majority-one position contributes either one or three
ones to the transcript, and a majority-zero position contributes none. For the lower bound,
fix the first message. The final speaker must already know the answer from that message and
their own view, since they will receive no more information.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
web draft, Example 12.18, p. 228, <https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

@[expose] public section

namespace Communication.MajorityParity

open Finset

local notation "Word" n:arg => (Fin n → ZMod 2)

private def maj (a b c : ZMod 2) := if a = b then a else c

private def pair {n : ℕ} (a b : Word n) := ∑ i, a i * b i

/-- **Parity of coordinatewise three-bit majorities.**
For three length-$n$ binary words, add their coordinatewise majority bits in $\mathbb F_2$.
The empty word contributes zero. Each player sees precisely two of the three words.

Source: Arora and Barak, 8 January 2007 draft, Example 12.18, p. 228,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the three-input function in the
example, represented using arithmetic on bits. -/
def answer {n : ℕ} (x y z : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i, if x i = y i then x i else z i

private theorem formula {n : ℕ} (x y z : Word n) :
    answer x y z = pair x y + pair x z + pair y z := by
  have h : ∀ a b c : ZMod 2, maj a b c = a*b + a*c + b*c := by decide
  change ∑ i, maj (x i) (y i) (z i) = _
  simp only [h, sum_add_distrib, pair]

private theorem cycle {n : ℕ} (x y z : Word n) : answer y z x = answer x y z := by
  have h : ∀ a b c : ZMod 2, maj b c a = maj a b c := by decide
  exact sum_congr rfl fun i _ ↦ h (x i) (y i) (z i)

/-- **Three simultaneous public bits compute parity of majorities.**
On any three binary words $x,y,z$ of the same length, each player writes the parity of the
coordinatewise AND of the two words they see. Adding all three messages modulo two gives the
answer for every input. The messages are single bits and no player needs their hidden word.

Source: Arora and Barak, 8 January 2007 draft, Example 12.18, p. 228,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The example states a three-bit bound.
The messages proved correct here count precisely the columns with two visible ones. -/
theorem three_writes {n : ℕ} (x y z : Fin n → ZMod 2) :
    answer x y z = (∑ i, y i * z i) + (∑ i, z i * x i) + (∑ i, x i * y i) := by
  rw [formula]; simp only [pair, mul_comm (z _) (x _)]; ring

/-- **A single player's local view in three-party blackboard communication.**
A bit-valued function of three inputs is local to a player if it can be computed from their
two visible words alone. The identity of this player is fixed for the function, not chosen
after seeing the three inputs.

Source: Arora and Barak, 8 January 2007 draft, §12.3 and Example 12.18, p. 228,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses three players who each
see the other two words. Here locality is expressed as factorization through a pair. -/
def Local {B : Type*} (f : B → B → B → ZMod 2) : Prop :=
  (∃ g : B → B → ZMod 2, ∀ x y z, f x y z = g y z) ∨
  (∃ g : B → B → ZMod 2, ∀ x y z, f x y z = g z x) ∨
  (∃ g : B → B → ZMod 2, ∀ x y z, f x y z = g x y)

private theorem rot {B : Type*} {f : B → B → B → ZMod 2} (h : Local f) :
    Local (fun x y z ↦ f y z x) := by
  rcases h with ⟨g,hg⟩ | ⟨g,hg⟩ | ⟨g,hg⟩
  · exact Or.inr (.inl ⟨g, fun x y z ↦ hg y z x⟩)
  · exact Or.inr (.inr ⟨g, fun x y z ↦ hg y z x⟩)
  · exact Or.inl ⟨g, fun x y z ↦ hg y z x⟩

private def unit {n : ℕ} (i : Fin n) : Word n := fun j ↦ if i = j then 1 else 0

private theorem delta {n : ℕ} (i : Fin n) (y z : Word n) :
    answer (unit i) y z = y i + z i + answer 0 y z := by
  simp [formula, pair, unit, ite_mul]

private theorem slopes {n : ℕ} {y z y' z' : Word n}
    (h : ∀ x, answer x y z = answer x y' z') (i : Fin n) : y i + z i = y' i + z' i := by
  have he := h (unit i); rw [delta, delta, h 0] at he; exact add_right_cancel he

private theorem cell_bound {n : ℕ} (S : Finset (Word n × Word n))
    (f : Word n → Word n → Word n → ZMod 2)
    (hf : Local f) (he : ∀ p ∈ S, ∀ x, answer x p.1 p.2 = f x p.1 p.2) : S.card ≤ 2 ^ n := by
  classical
  have bound (v : Word n × Word n → Word n) (hv : Set.InjOn v ↑S) : S.card ≤ 2 ^ n := by
    have hh := card_le_card_of_injOn v (t := univ) (fun _ _ ↦ mem_univ _) hv
    simpa [ZMod.card] using hh
  rcases hf with ⟨g,hg⟩ | ⟨g,hg⟩ | ⟨g,hg⟩
  · apply bound Prod.fst
    have same (p : Word n × Word n) (hp : p ∈ S) : p.1 = p.2 := by
      funext i
      have ha : answer (unit i) p.1 p.2 = answer 0 p.1 p.2 := by
        rw [he p hp, he p hp, hg, hg]
      rw [delta] at ha
      have hz : p.1 i + p.2 i = 0 := add_right_cancel (ha.trans (zero_add _).symm)
      exact (show ∀ a b : ZMod 2, a + b = 0 → a = b by decide) _ _ hz
    intro p hp q hq eq; exact Prod.ext eq ((same p hp).symm.trans (eq.trans (same q hq)))
  · apply bound Prod.snd
    rintro ⟨y,z⟩ hp ⟨y',z'⟩ hq ez; change z = z' at ez; subst z'
    refine Prod.ext (funext fun i ↦ add_right_cancel (slopes (y := y) (y' := y') (z := z)
      (z' := z) (fun x ↦ ?_) i)) rfl
    rw [he (y,z) hp, he (y',z) hq, hg, hg]
  · apply bound Prod.fst
    rintro ⟨y,z⟩ hp ⟨y',z'⟩ hq ey; change y = y' at ey; subst y'
    refine Prod.ext rfl (funext fun i ↦ add_left_cancel (slopes (y := y) (y' := y) (z := z)
      (z' := z') (fun x ↦ ?_) i))
    rw [he (y,z) hp, he (y,z') hq, hg, hg]

private theorem no_first {n : ℕ} (hn : 2 ≤ n) (a : Word n → Word n → ZMod 2)
    (reply : ZMod 2 → Word n → Word n → Word n → ZMod 2) (hr : ∀ b, Local (reply b))
    (protocol : ∀ x y z, answer x y z = reply (a y z) x y z) : False := by
  classical
  let S (b : ZMod 2) := univ.filter fun p : Word n × Word n ↦ a p.1 p.2 = b
  have bound (b : ZMod 2) : (S b).card ≤ 2 ^ n := cell_bound _ _ (hr b) (by
    intro p hp x; rw [protocol, (mem_filter.mp hp).2])
  have hsum := Finset.sum_le_sum (s := (univ : Finset (ZMod 2))) (fun b _ ↦ bound b)
  simp [S, sum_card_fiberwise_eq_card_filter, ZMod.card] at hsum
  have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  nlinarith

/-- **Two adaptive writes cannot compute parity of majorities at width at least two.**
For three $n$-bit words, $n\ge2$, let any player write a single bit from their local view.
Conditional on this bit the next speaker may be any of the three. No choice of local function
for that second speaker recovers the answer on all inputs. Thus two public bits do not suffice
when all players must
learn the answer.

Source: Arora and Barak, 8 January 2007 draft, Example 12.18, p. 228,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source states complexity three and
explains the upper bound. This matching lower bound for $n\ge2$, allowing the second speaker
to depend on the first bit, is proved here. -/
theorem two_writes_impossible {n : ℕ} (hn : 2 ≤ n)
    (first : (Fin n → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) (hf : Local first)
    (reply : ZMod 2 → (Fin n → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2)
    (hr : ∀ b, Local (reply b)) : ¬∀ x y z, answer x y z = reply (first x y z) x y z := by
  intro hp
  rcases hf with ⟨g,hg⟩ | ⟨g,hg⟩ | ⟨g,hg⟩
  · exact no_first hn g reply hr (fun x y z ↦ by rw [hp, hg])
  · apply no_first hn g (fun b x y z ↦ reply b z x y) (fun b ↦ rot (rot (hr b)))
    intro x y z; rw [cycle z x y, hp, hg]
  · apply no_first hn g (fun b x y z ↦ reply b y z x) (fun b ↦ rot (hr b))
    intro x y z; rw [← cycle x y z, hp, hg]

end Communication.MajorityParity
