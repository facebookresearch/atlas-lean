/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Reports of disjoint neighboring swaps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan uses words of aligned symbols and substitution
neighborhoods. The edit channel here transposes disjoint neighboring positions; the proof counts
reports rather than scripts.

Proof outline: when the first two symbols agree, keeping them simulates their swap with no extra
budget; otherwise the unchanged-first and swapped-first branches start with different symbols and
cannot collide. `exactBall` uses this to identify `ball` with the reachable words and `ways` with
their number.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DisjointAdjacentSwapVolume
open Finset
variable {A : Type*} [DecidableEq A]

/-- **Legal disjoint transposition script.** Reading left to right, either leave the
first symbol alone or exchange the first two and continue strictly after them. The budget
is an upper bound, not an exact number, and the swap rule allows identical symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan describes aligned words as inputs and outputs of
a channel. These scripts model a different, explicitly local transposition channel. -/
inductive Reach : ℕ → List A → List A → Prop where
  | nil (k) : Reach k [] []
  | keep {k x y} (a) : Reach k x y → Reach k (a::x) (a::y)
  | swap {k x y} (a b) : Reach k x y → Reach (k+1) (a::b::x) (b::a::y)

/-- **Candidate report set.** For a word of length at most one, or for budget zero, the
set holding only the word. For `a :: b :: xs` and budget `k + 1`, the words `a :: y` for `y`
in the set of `b :: xs` at budget `k + 1`, together with, when `a ≠ b`, the words
`b :: a :: y` for `y` in the set of `xs` at budget `k`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. The source discusses sets of received words. This
recursive set is defined here.
-/
def ball : List A → ℕ → Finset (List A)
  | [],_ => {[]}
  | [a],_ => {[a]}
  | a::b::xs,0 => {a::b::xs}
  | a::b::xs,k+1 => (ball (b::xs) (k+1)).image (a::·) ∪
      (if a=b then ∅ else (ball xs k).image (fun y ↦ b::a::y))

/-- **Report-count recurrence.** Equal to one for a word of length at most one or for
budget zero; for `a :: b :: xs` and budget `k + 1`, the value of `b :: xs` at budget `k + 1`,
plus, when `a ≠ b`, the value of `xs` at budget `k`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan defines Hamming-ball neighborhoods under
substitutions. This recurrence is defined here. -/
def ways : List A → ℕ → ℕ
  | [],_ | [_],_ | _::_::_,0 => 1
  | a::b::xs,k+1 => ways (b::xs) (k+1)+(if a=b then 0 else ways xs k)

omit [DecidableEq A] in
private theorem mono {k : ℕ} {x y : List A} (h : Reach k x y) : Reach (k+1) x y := by
  induction h with
  | nil => exact .nil _
  | keep a _ ih => exact .keep a ih
  | swap a b _ ih => exact .swap a b ih

omit [DecidableEq A] in
private theorem same (k : ℕ) (x : List A) : Reach k x x := by
  induction x with
  | nil => exact .nil _
  | cons a x ih => exact .keep a ih

/-- **The recurrence gives exactly the reports allowed by the original scripts.**
For every finite word over an alphabet with decidable equality and every nonnegative
budget, membership in the report set is equivalent to reachability by disjoint adjacent
swaps. Its cardinality is the recurrence above, even if different scripts on repeated
symbols produce the same output. No finiteness assumption on the alphabet is necessary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. The model is motivated by word decoding in Vadhan, but
disjoint transpositions, the neutral-swap reduction and the exact volume here are separate
results. -/
theorem exactBall (x : List A) (k : ℕ) :
    (∀ y,y ∈ ball x k ↔ Reach k x y) ∧ (ball x k).card=ways x k := by
  have zero {x y : List A} (h : Reach 0 x y) : y=x := by
    generalize eq : 0=k at h; induction h with
    | nil => rfl
    | keep a h ih => exact congrArg (a::·) (ih eq)
    | swap a b _ _ => omega
  induction x,k using ball.induct with
  | case1 k => simp only [ball,ways,card_singleton,and_true,mem_singleton]; intro y; constructor
               · rintro rfl; exact .nil _
               · intro h; cases h; rfl
  | case2 a k => simp only [ball,ways,card_singleton,and_true,mem_singleton]; intro y; constructor
                 · rintro rfl; exact same ..
                 · intro h; cases h with | keep _ t => cases t; rfl
  | case3 a b xs =>
    simp only [ball,ways,card_singleton,and_true,mem_singleton]; intro y; constructor
    · rintro rfl; exact same ..
    · exact zero
  | case4 a b xs k left right =>
    simp only [ball,ways]; constructor
    · intro y; constructor
      · intro h; rcases mem_union.mp h with h|h
        · obtain ⟨z,hz,rfl⟩ := mem_image.mp h; exact .keep _ ((left.1 z).mp hz)
        · split_ifs at h with eq
          · simp at h
          · obtain ⟨z,hz,rfl⟩ := mem_image.mp h; exact .swap _ _ ((right.1 z).mp hz)
      · intro h; cases h with
        | keep a t => exact mem_union_left _ (mem_image_of_mem _ ((left.1 _).mpr t))
        | swap a b t =>
          by_cases eq : a=b
          · subst b; exact mem_union_left _ (mem_image_of_mem _ ((left.1 _).mpr (.keep _ (mono t))))
          · apply mem_union_right; rw [ite_eq_right eq]
            exact mem_image_of_mem _ ((right.1 _).mpr t)
    · have inject (c : A) : Function.Injective (c::· : List A → List A) :=
        fun _ _ h ↦ (List.cons.inj h).2
      by_cases eq : a=b
      · simp [eq,left.2,card_image_of_injective _ (inject b)]
      · rw [ite_eq_right eq,ite_eq_right eq,card_union_of_disjoint]
        · rw [card_image_of_injective _ (inject _),card_image_of_injective _
            (show Function.Injective (fun y : List A ↦ b::a::y) from (inject b).comp (inject a)),
            left.2,right.2]
        · apply disjoint_left.mpr; intro y h g; obtain ⟨z,_,rfl⟩ := mem_image.mp h
          obtain ⟨w,_,e⟩ := mem_image.mp g; exact eq (List.cons.inj e).1.symm

end MathlibExt.InformationTheory.DisjointAdjacentSwapVolume
