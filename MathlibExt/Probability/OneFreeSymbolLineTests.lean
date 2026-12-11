/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Permutation lines for exact symbol-fixing extraction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.4, Problem 6.11, p. 208. Vadhan asks about extraction
from symbol-fixing sources. The exact line test and uniqueness of the Boolean rule in the
one-free-symbol regime are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.OneFreeSymbolLineTests
open Finset

/-- **Uniformity on individual symbol lines.** Let a rule map several input symbols to
one output in the same finite alphabet. If any one coordinate is uniform and the rest are
fixed, the output is uniform exactly when the corresponding line is a permutation. It is
already enough for every possible output to be hit: equal finite input and output sizes
turn surjectivity into bijectivity. The counts also apply to a singleton alphabet.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.4, Problem 6.11, p. 208. Problem 6.11 asks about
general symbol-fixing sources. The exact permutation-line characterization uses one free symbol
and no output compression. -/
theorem lines {I A : Type*} [DecidableEq I] [Fintype A] [DecidableEq A] (F : (I → A) → A) :
    (∀ x i y, #{a : A | F (Function.update x i a)=y}=1) ↔
      ∀ x i, Function.Bijective (fun a ↦ F (Function.update x i a)) := by
  classical
  constructor
  · intro h x i; apply (Finite.surjective_iff_bijective).mp; intro y
    have ne : (univ.filter (fun a ↦ F (Function.update x i a)=y)).Nonempty :=
      card_pos.mp (by rw [h]; decide)
    obtain ⟨a,ha⟩ := ne; exact ⟨a,(mem_filter.mp ha).2⟩
  · intro h x i y; obtain ⟨a,eq⟩ := (h x i).2 y
    have one : univ.filter (fun b : A ↦ F (Function.update x i b)=y) = {a} := by
      ext b; simp only [mem_filter,mem_univ,true_and,mem_singleton]; rw [← eq]
      exact (h x i).1.eq_iff
    rw [one,card_singleton]

/-- **Bit extracted from a support set.** Encode Boolean inputs by the finite set of
positions containing a one. Output the parity of its size, possibly complemented by a
single fixed bit. This notation includes the empty support.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.4, Problem 6.11, p. 208. Vadhan discusses parity on
independent bits. The exact source family here has only one unconstrained fair input bit. -/
def parityBit {I : Type*} (base : Bool) (S : Finset I) := xor base (decide (S.card%2=1))

/-- **Boolean rules are forced to be parity or its complement.** For Boolean inputs on
finitely many positions, require a perfectly uniform bit on every line obtained by leaving
one bit fair and fixing all others. In support-set notation this says adding any missing
position must switch the output. Without assuming linearity, the rule is determined on
every support by its value on the empty support, and both choices work. The proof works
for finite supports even if the ambient coordinate index is not finite.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.4, Problem 6.11, p. 208. The textbook asks about
extracting from symbol-fixing sources. The uniqueness here is for exact extraction of one bit
with only one free input bit. -/
theorem onlyParity {I : Type*} [DecidableEq I] (f : Finset I → Bool) :
    (∀ S i, i ∉ S → f (insert i S) ≠ f S) ↔ ∀ S, f S=parityBit (f ∅) S := by
  have toggle (b : Bool) (S : Finset I) (i : I) (hi : i ∉ S) :
      parityBit b (insert i S)= !(parityBit b S) := by
    unfold parityBit; rw [card_insert_of_notMem hi]; by_cases odd : S.card%2=1
    · have even : (S.card+1)%2 ≠ 1 := by omega
      cases b <;> simp [odd,even]
    · have even : (S.card+1)%2=1 := by omega
      cases b <;> simp [odd,even]
  constructor
  · intro flip S; induction S using Finset.induction_on with
    | empty => simp [parityBit]
    | @insert i S hi ih =>
      rw [toggle _ _ _ hi,← ih]; have ne := flip S i hi
      cases a : f (insert i S) <;> cases b : f S <;> simp_all
  · intro h S i hi; rw [h (insert i S),toggle _ _ _ hi,h S]; cases parityBit (f ∅) S <;> decide

end MathlibExt.Probability.OneFreeSymbolLineTests
