/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic

/-! # Opposite bit pairs and tiles of lengths one and two -/

@[expose] public section

namespace OppositeBlock

/-- **Encode letters by opposite ordered bit pairs.**
The first letter (false) emits 01; the second (true) emits 10. The input order is retained.

Source: J. Hopcroft, R. Motwani and J. Ullman, Introduction to Automata Theory, Languages, and
Computation, third edition, Pearson New International Edition (ISBN 978-1-292-05616-6),
publisher's sample PDF of 24 February 2024, §4.2, worked inverse-image example, p. 143,
<https://pearson.de/media/muster/ext/9781292056166.pdf>. This is the substitution in the worked
example. -/
def encode : List Bool → List Bool
  | [] => []
  | false :: xs => false :: true :: encode xs
  | true :: xs => true :: false :: encode xs

/-- **Read a concatenation of tiles 1 and 00.**
A one completes a tile immediately. At a zero the next bit must also be zero; a final
unpaired zero fails. The empty sequence passes.

Source: J. Hopcroft, R. Motwani and J. Ullman, Introduction to Automata Theory, Languages, and
Computation, third edition, Pearson New International Edition (ISBN 978-1-292-05616-6),
publisher's sample PDF of 24 February 2024, §4.2, worked inverse-image example, p. 143,
<https://pearson.de/media/muster/ext/9781292056166.pdf>. The procedure here decides the target
language of the example. -/
def accepts : List Bool → Bool
  | [] => true
  | true :: xs => accepts xs
  | false :: false :: xs => accepts xs
  | _ => false

private def tile (b : Bool) : List Bool := if b then [true] else [false,false]

private theorem fromTiles (xs : List Bool) : accepts (xs.flatMap tile) = true := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> exact ih

private theorem toTiles : ∀ w : List Bool, accepts w = true → ∃ xs : List Bool, xs.flatMap tile = w
  | [], _ => ⟨[], rfl⟩
  | true :: w, h => by obtain ⟨xs,rfl⟩ := toTiles w h; exact ⟨true :: xs,rfl⟩
  | false :: false :: w, h => by obtain ⟨xs,rfl⟩ := toTiles w h; exact ⟨false :: xs,rfl⟩
  | [false], h => by contradiction
  | false :: true :: _, h => by contradiction

private def pairs : Nat → List Bool
  | 0 => []
  | n+1 => true :: false :: pairs n

private theorem good (n : Nat) : accepts (encode (pairs n)) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem recover : ∀ w : List Bool, accepts (encode w) = true → ∃ n, w = pairs n
  | [], _ => ⟨0,rfl⟩
  | false :: _, h => by contradiction
  | [true], h => by contradiction
  | true :: true :: _, h => by contradiction
  | true :: false :: w, h => by obtain ⟨n,rfl⟩ := recover w h; exact ⟨n+1,rfl⟩

private theorem pair_form (n : Nat) : pairs n = (List.replicate n [true,false]).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs, List.replicate_succ, ih]

/-- **Inverse image of the tile language under opposite-pair substitution.**
For each word over the two input letters, its encoding factors into 1 and 00 tiles exactly
when it consists of some number of copies of the second letter followed by the first.
Zero copies are allowed. The tile list at the left and the repetition count at the right
are witnesses for the two language memberships.

Source: J. Hopcroft, R. Motwani and J. Ullman, Introduction to Automata Theory, Languages, and
Computation, third edition, Pearson New International Edition (ISBN 978-1-292-05616-6),
publisher's sample PDF of 24 February 2024, §4.2, worked inverse-image example, p. 143,
<https://pearson.de/media/muster/ext/9781292056166.pdf>. The example identifies the inverse
image with the star of the pair ba. -/
theorem preimage (w : List Bool) :
    (∃ xs : List Bool, xs.flatMap (fun b => if b then [true] else [false,false]) = encode w) ↔
      ∃ n : Nat, w = (List.replicate n [true,false]).flatten := by
  constructor
  · rintro ⟨xs,h⟩
    have ok : accepts (encode w) = true := by rw [← h]; exact fromTiles xs
    obtain ⟨n,hn⟩ := recover w ok
    exact ⟨n,hn.trans (pair_form n)⟩
  · rintro ⟨n,hn⟩
    rw [← pair_form] at hn
    subst w
    exact toTiles _ (good n)

end OppositeBlock
