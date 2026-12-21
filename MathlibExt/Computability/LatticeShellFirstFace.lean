/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! # Disjoint first-face enumeration of finite box shells -/

@[expose] public section
namespace ShellFaces
open Finset

/-- **Generate the words of a fixed length over a finite coordinate alphabet.**
The zero-dimensional box contains a single empty tuple even for an empty alphabet.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.4.1, enumeration for Hilbert, pp. 174–175,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the finite
box from which the integer search shells are formed. -/
def box {A : Type*} [DecidableEq A] (D : Finset A) : Nat → Finset (List A)
  | 0 => {[]} | n+1 => D.biUnion (fun x => (box D n).image (x::·))

/-- **Emit a shell tuple when its first exterior coordinate is encountered.**
An exterior head allows any remaining outer-box tuple. An interior head passes the same
shell obligation to the tail. In dimension zero there is no exterior coordinate to emit.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.4.1, enumeration for Hilbert, pp. 174–175,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This refines the
text's increasing-box enumeration to a recursive split. -/
def shell {A : Type*} [DecidableEq A] (D I : Finset A) : Nat → Finset (List A)
  | 0 => ∅
  | n+1 => ((D \ I).biUnion (fun x => (box D n).image (x::·))) ∪
      (I.biUnion (fun x => (shell D I n).image (x::·)))

private theorem sz {A : Type*} [DecidableEq A] (Z : Finset A) (k : Nat) :
    (box Z k).card=Z.card^k := by
    induction k with
    | zero => simp [box]
    | succ k ih =>
      rw [box,Finset.card_biUnion]
      · simp [Finset.card_image_of_injective _ List.cons_injective,ih,pow_succ,Nat.mul_comm]
      · intro x _ y _ ne; apply Finset.disjoint_left.mpr; simp; grind

/-- **Select the first exterior symbol at one fixed coordinate of the shell.**
An interior prefix of length $j$ precedes that symbol, then an arbitrary outer suffix of
length $k$ follows. No tuple from a different first-exterior position belongs to this face
(`face_disjoint`).

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.4.1, enumeration for Hilbert, pp. 174–175,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This isolates one
disjoint part of the search shell at an arbitrary dimension. -/
def face {A : Type*} [DecidableEq A] (D I : Finset A) : Nat → Nat → Finset (List A)
  | 0,k => (D \ I).biUnion (fun x => (box D k).image (x::·))
  | j+1,k => I.biUnion (fun x => (face D I j k).image (x::·))

/-- **Face size factors into choices before, at and after the first exterior position.**
In particular the first-coordinate cells and deeper-coordinate cells need not have the
same size, even though their union is the complete shell (`shell_eq_biUnion_face`).

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.4.1, enumeration for Hilbert, pp. 174–175,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This count refines
the whole-shell size used in the search. -/
theorem faceSize {A : Type*} [DecidableEq A] (D I : Finset A) (j k : Nat) :
    (face D I j k).card=I.card^j*(D \ I).card*D.card^k := by
  have dis (S : Finset (List A)) (Z : Finset A) :
      (Z : Set A).Pairwise (Function.onFun Disjoint (fun x => S.image (x::·))) := by
    intro x _ y _ ne; apply Finset.disjoint_left.mpr; simp; grind
  induction j with
  | zero => rw [face,Finset.card_biUnion (dis ..)]
            simp [Finset.card_image_of_injective _ List.cons_injective,sz,Nat.mul_comm]
  | succ j ih => rw [face,Finset.card_biUnion (dis ..)]
                 simp [Finset.card_image_of_injective _ List.cons_injective,ih,pow_succ]; ring

/-- **Faces at different first-exterior positions are disjoint.** A tuple in the face with
first exterior position $j$ has interior symbols before position $j$ and an exterior symbol
at position $j$, so it lies in no face with a different first exterior position, whatever
the suffix lengths.

Source: derived here. -/
theorem face_disjoint {A : Type*} [DecidableEq A] (D I : Finset A) {j j' : Nat} (ne : j ≠ j')
    (k k' : Nat) : Disjoint (face D I j k) (face D I j' k') := by
  induction j generalizing j' with
  | zero =>
    cases j' with
    | zero => exact absurd rfl ne
    | succ j' =>
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [face, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff] at h1 h2
      obtain ⟨x, ⟨_, xi⟩, t, _, rfl⟩ := h1
      obtain ⟨y, yi, t', _, e⟩ := h2
      cases e; exact xi yi
  | succ j ih =>
    cases j' with
    | zero =>
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [face, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff] at h1 h2
      obtain ⟨x, xi, t, _, rfl⟩ := h1
      obtain ⟨y, ⟨_, yi⟩, t', _, e⟩ := h2
      cases e; exact yi xi
    | succ j' =>
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [face, Finset.mem_biUnion, Finset.mem_image] at h1 h2
      obtain ⟨x, _, t, ht, rfl⟩ := h1
      obtain ⟨y, _, t', ht', e⟩ := h2
      cases e
      exact Finset.disjoint_left.mp (ih (by omega)) ht ht'

/-- **The shell is the union of its first faces.** In dimension $n$ the shell is the union,
over the first exterior positions $j<n$, of the faces with interior prefix length $j$ and outer
suffix length $n-1-j$.

Source: derived here. -/
theorem shell_eq_biUnion_face {A : Type*} [DecidableEq A] (D I : Finset A) (n : Nat) :
    shell D I n = (range n).biUnion (fun j => face D I j (n - 1 - j)) := by
  induction n with
  | zero => simp [shell]
  | succ n ih =>
    ext w
    simp only [shell, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
      ih]
    constructor
    · rintro (⟨x, hx, t, ht, rfl⟩ | ⟨x, hx, t, ⟨j, hj, ht⟩, rfl⟩)
      · exact ⟨0, by omega, by
          simp only [face, Finset.mem_biUnion, Finset.mem_image]
          exact ⟨x, hx, t, by simpa using ht, rfl⟩⟩
      · refine ⟨j + 1, by omega, ?_⟩
        have e : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
        rw [e]; simp only [face, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨x, hx, t, ht, rfl⟩
    · rintro ⟨j, hj, hw⟩
      cases j with
      | zero =>
        left; simp only [face, Finset.mem_biUnion, Finset.mem_image] at hw
        obtain ⟨x, hx, t, ht, rfl⟩ := hw
        exact ⟨x, hx, t, by simpa using ht, rfl⟩
      | succ j =>
        right
        have e : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
        rw [e] at hw; simp only [face, Finset.mem_biUnion, Finset.mem_image] at hw
        obtain ⟨x, hx, t, ht, rfl⟩ := hw
        exact ⟨x, hx, t, ⟨j, by omega, ht⟩, rfl⟩

/-- **The recursive first-face output is exactly the outer box minus the inner box.**
For nested finite alphabets, the emitted tuples have the prescribed length, use only
outer symbols, and have at least one exterior coordinate. Hence their number plus the
inner box size equals the outer box size.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.4.1, enumeration for Hilbert, pp. 174–175,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source gives the
shell size for integer boxes. The construction and the nested-alphabet specification below
also explain how to enumerate only new tuples. -/
theorem exactShell {A : Type*} [DecidableEq A] (D I : Finset A) (sub : I ⊆ D) (n : Nat) :
    shell D I n=box D n \ box I n ∧ (shell D I n).card+I.card^n=D.card^n ∧
    ∀ w, w ∈ shell D I n ↔ w.length=n ∧ (∀ a ∈ w, a ∈ D) ∧ ∃ a ∈ w, a ∉ I := by
  have mem (Z : Finset A) (k : Nat) (w : List A) :
      w ∈ box Z k ↔ w.length=k ∧ ∀ a ∈ w, a ∈ Z := by
    induction k generalizing w with
    | zero => cases w <;> simp [box]
    | succ k ih => cases w <;> simp [box,ih]; grind
  have diff (k : Nat) : shell D I k=box D k \ box I k := by
    induction k with
    | zero => simp [shell,box]
    | succ k ih => ext w; cases w <;> simp [shell,box,ih]; grind
  have hs : box I n ⊆ box D n := fun w h => (mem ..).2 ⟨((mem ..).1 h).1,
    fun a m => sub (((mem ..).1 h).2 a m)⟩
  rw [diff]; refine ⟨rfl,?_,?_⟩
  · rw [card_sdiff_of_subset hs,sz,sz]; have le := Finset.card_le_card hs; rw [sz,sz] at le; omega
  · intro w; simp [mem]; grind

/-- **An integer shell of positive radius has the difference-of-odd-powers size.**
In dimension $n$ extend radius $r$ to $r+1$. The outer side has $2r+3$ integer points and the
inner side $2r+1$, so the formula also covers a zero-dimensional box with empty shell.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.4.1, enumeration for Hilbert, pp. 174–175,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the exact
shell count used by the textbook enumeration, with the first positive radius numbered by
taking $r=0$. -/
theorem integerShell (r n : Nat) :
    (shell (Icc (-(r:ℤ)-1) ((r:ℤ)+1)) (Icc (-(r:ℤ)) (r:ℤ)) n).card+(2*r+1)^n=(2*r+3)^n := by
  have sub : Icc (-(r:ℤ)) (r:ℤ) ⊆ Icc (-(r:ℤ)-1) ((r:ℤ)+1) := by intro i hi; simp_all; omega
  have c := (exactShell _ _ sub n).2.1
  simp only [Int.card_Icc] at c
  have hi : ((r:ℤ)+1-(-r)).toNat=2*r+1 := by omega
  have ho : ((r:ℤ)+1+1-(-r-1)).toNat=2*r+3 := by omega
  simpa only [hi,ho] using c

end ShellFaces
