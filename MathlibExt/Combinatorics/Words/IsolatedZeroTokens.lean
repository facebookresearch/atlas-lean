/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! # Tiling a binary word by single ones and zero-one pairs -/

@[expose] public section
namespace ZeroTiles

/-- **Encode a token stream using the words one and zero-one.**
A true token selects the two-letter tile; a false token selects the singleton. Each zero
is consequently followed immediately by a one. Parsing left to right recovers the tile
boundaries because the first bit distinguishes the two cases.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.13(5), p. 85,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This token alphabet
supplies an unambiguous expression for the follow condition. -/
def encode : List Bool → List Bool
  | [] => []
  | false::xs => true::encode xs
  | true::xs => false::true::encode xs

/-- **Decode the next bit or reject an unpaired zero.**
A terminal zero or consecutive zeros cannot begin a valid tile. When decoding succeeds,
the number of true tokens is the number of zeros of the input, so requiring this count
to be even enforces the second part of the exercise.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.13(5), p. 85,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This decoder and
uniqueness check are supplied for the exercise's language. -/
def decode : List Bool → Option (List Bool)
  | [] => some []
  | true::w => (decode w).map (false::·)
  | false::true::w => (decode w).map (true::·)
  | _ => none

/-- **Generate the words having a given token length and number of paired tiles.**
A positive token length permits a leading singleton, or a leading pair if a pair remains
to be spent. The parameters are tokens and pairs, not characters and pairs.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.13(5), p. 85,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This finite generator
is used for the enumeration refinement. -/
def words : Nat → Nat → List (List Bool)
  | 0,0 => [[]]
  | 0,_+1 => []
  | m+1,0 => (words m 0).map (true::·)
  | m+1,k+1 => (words m (k+1)).map (true::·) ++ (words m k).map (false::true::·)

private theorem counted (m k : Nat) : (words m k).length = m.choose k ∧ (words m k).Nodup ∧
    ∀ w, w ∈ words m k ↔ ∃ s, encode s=w ∧ s.length=m ∧ s.count true=k := by
  induction m generalizing k with
  | zero => cases k <;> simp [words,encode]
  | succ m ih =>
    cases k with
    | zero =>
      obtain ⟨len,nd,mem⟩ := ih 0
      refine ⟨by simp [words,len],nd.map (fun _ _ e => List.cons.inj e |>.2),?_⟩
      intro w; constructor
      · intro h; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h; obtain ⟨s,rfl,l,c⟩ := (mem v).mp hv
        exact ⟨false::s,rfl,by simp [l],by simp [c]⟩
      · rintro ⟨s,rfl,l,c⟩; cases s with
        | nil => simp at l
        | cons b s =>
          cases b with
          | true => simp at c
          | false =>
            apply List.mem_map.mpr
            exact ⟨_,(mem _).2 ⟨s,rfl,by simpa using l,by simpa using c⟩,rfl⟩
    | succ k =>
      obtain ⟨l,d,h⟩ := ih (k+1); obtain ⟨l',d',h'⟩ := ih k
      refine ⟨by simp [words,l,l',Nat.choose_succ_succ,Nat.add_comm],?_,?_⟩
      · apply List.Nodup.append (d.map (fun _ _ e => List.cons.inj e |>.2))
          (d'.map (fun _ _ e => List.cons.inj (List.cons.inj e).2 |>.2))
        intro w p q; obtain ⟨_,_,rfl⟩ := List.mem_map.mp p; obtain ⟨_,_,e⟩ := List.mem_map.mp q
        cases e
      · intro w; constructor
        · intro hw; rcases List.mem_append.mp hw with p|p
          · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp p; obtain ⟨s,rfl,ls,cs⟩ := (h v).mp hv
            exact ⟨false::s,rfl,by simp [ls],by simp [cs]⟩
          · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp p; obtain ⟨s,rfl,ls,cs⟩ := (h' v).mp hv
            exact ⟨true::s,rfl,by simp [ls],by simp [cs]⟩
        · rintro ⟨s,rfl,ls,cs⟩; cases s with
          | nil => simp at ls
          | cons b s =>
            cases b with
            | false => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr
                ⟨_,(h _).2 ⟨s,rfl,by simpa using ls,by simpa using cs⟩,rfl⟩))
            | true => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
                ⟨_,(h' _).2 ⟨s,rfl,by simpa using ls,by simpa using cs⟩,rfl⟩))

/-- **Exactly a binomial number of words have the specified even number of zeros.**
With $m$ tiles and $2k$ pairs the bit length is $m+2k$. The generator lists precisely
those encodings, once each, and its length is $\binom m{2k}$. The inverse decoder recovers
each tile stream. If more pairs are requested than there are tiles the list is empty.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.13(5), p. 85,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise asks for
a regular expression; unique decoding and the refinement by length are established here for
its binary language. -/
theorem enumerate (m k : Nat) :
    (∀ s, decode (encode s) = some s ∧ (encode s).length = s.length+s.count true) ∧
    (words m (2*k)).length = m.choose (2*k) ∧ (words m (2*k)).Nodup ∧
    ∀ w, w ∈ words m (2*k) ↔ ∃ s, encode s=w ∧ s.length=m ∧ s.count true=2*k := by
  refine ⟨?_,counted ..⟩; intro s; induction s with
  | nil => simp [decode,encode]
  | cons b s ih => cases b <;> simp [encode,decode,ih] <;> omega

end ZeroTiles
