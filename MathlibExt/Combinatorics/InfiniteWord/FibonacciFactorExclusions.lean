/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Infix
import Mathlib.Tactic

/-! # Four local exclusions for the finite Fibonacci words -/

@[expose] public section
namespace FibExclusions

/-- **Finite Fibonacci words in the older-block-first orientation.**
The index is shifted down by one: the first two words are the singleton zero and singleton
one. To form the next word, concatenate the older of the two previous words before the newer.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 26(c–f), pp. 15–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This follows the
recurrence of the exercise with zero-based indices. -/
def word : Nat → List Bool
  | 0 => [false]
  | 1 => [true]
  | n+2 => word n ++ word (n+1)

private def forbidden : List (List Bool) :=
  [[false,false],[true,true,true],[false,true,false,true,false],
   [true,true,false,true,true,false,true,true]]

private def tile (b : Bool) := if b then word 6 else word 5
private theorem tiles (n : Nat) : ∃ bs : List Bool, word (5+n) = bs.flatMap tile := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨[false],by simp [tile]⟩
  | one => exact ⟨[true],by simp [tile]⟩
  | more n ih jh => obtain ⟨u,hu⟩ := ih; obtain ⟨v,hv⟩ := jh
                    exact ⟨u++v,by rw [List.flatMap_append,←hu,←hv]; rfl⟩

private theorem no_tiles (p : List Bool) (hp : p ∈ forbidden) (bs : List Bool) :
    ¬p <:+: bs.flatMap tile := by
  have short : ∀ b, p.length ≤ (tile b).length :=
    (by decide : ∀ p ∈ forbidden, ∀ b, p.length ≤ (tile b).length) p hp
  have single : ∀ b, ¬p <:+: tile b :=
    (by decide : ∀ p ∈ forbidden, ∀ b, ¬p <:+: tile b) p hp
  have pair : ∀ b c, ¬p <:+: tile b ++ tile c :=
    (by decide : ∀ p ∈ forbidden, ∀ b c, ¬p <:+: tile b ++ tile c) p hp
  induction bs with
  | nil => intro e; exact single false (e.trans (List.nil_prefix.isInfix))
  | cons b bs ih => cases bs with
    | nil => simpa using single b
    | cons c rest =>
      rw [List.flatMap_cons]; intro bad
      rcases List.infix_append_iff.mp bad with left | right | ⟨u,v,uv,hu,hv⟩
      · exact single _ left
      · exact ih right
      · have len : v.length ≤ (tile c).length := by
          have h := short c; rw [uv,List.length_append] at h; omega
        have pre : v <+: tile c := List.prefix_of_prefix_length_le hv (List.prefix_append _ _) len
        apply pair b c; exact List.infix_append_iff.mpr (.inr (.inr ⟨u,v,uv,hu,pre⟩))

/-- **Four forbidden factors, including an independent fourth obstruction.**
No finite word in this Fibonacci recurrence contains 00, 111, 01010 or 11011011 contiguously.
The last pattern itself contains none of the first three. Thus merely forbidding the first
three does not describe all factors. The proof uses two consecutive Fibonacci words as
tiles, whose lengths exceed or equal the largest tested pattern length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 26(c–f), pp. 15–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The first three
patterns are requested; the fourth witness and the tiling argument are provided here for the
additional exercise. -/
theorem exclusions (n : Nat) :
    let f : List Bool := [true,true,false,true,true,false,true,true]
    let ps : List (List Bool) := [[false,false],[true,true,true],[false,true,false,true,false]]
    (∀ p ∈ f::ps, ¬p <:+: word n) ∧ (∀ p ∈ ps, ¬p <:+: f) := by
  intro f ps; refine ⟨?_,by decide⟩; intro p hp
  have good : p ∈ forbidden := by simpa [forbidden,f,ps,or_comm,or_left_comm,or_assoc] using hp
  by_cases h : n < 5
  · interval_cases n <;> revert p <;> decide
  · obtain ⟨bs,e⟩ := tiles (n-5); rw [show 5+(n-5) = n by omega] at e
    rw [e]; exact no_tiles p good bs

end FibExclusions
