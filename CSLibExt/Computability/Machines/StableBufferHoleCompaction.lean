/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Stable compaction of ignored markers by adjacent slides -/

@[expose] public section
namespace HolePacking

/-- **Count hole-before-live pairs in the physical tape block.**
None is an ignored marker. Every some cell, including a genuine logical blank when the
alphabet has one, contributes a live position.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Appendix 1.A, buffer-zone encoding, pp. 36–37,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The appendix's ignored buffer symbol
motivates this model; the cited pages contain neither the slide model nor the distance theorem. -/
def debt {A : Type*} : List (Option A) → Nat
  | [] => 0 | none::w => (w.filterMap id).length+debt w | some _::w => debt w

/-- **Exchange one ignored marker with one neighboring live cell in either direction.**
The common surrounding cells are untouched. Exchanging two live entries is not a permitted
move.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Appendix 1.A, buffer-zone encoding, pp. 36–37,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The appendix's ignored buffer symbol
motivates this model; the cited pages contain neither the slide model nor the distance theorem. -/
inductive Slide {A : Type*} : List (Option A) → List (Option A) → Prop where
  | right (l : List (Option A)) (a : A) (r) : Slide (l++none::some a::r) (l++some a::none::r)
  | left (l : List (Option A)) (a : A) (r) : Slide (l++some a::none::r) (l++none::some a::r)

/-- **A schedule of length $n$ makes precisely $n$ adjacent slides.**
Length zero preserves the block; positive length records the first local exchange and
continues from the resulting physical arrangement.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Appendix 1.A, buffer-zone encoding, pp. 36–37,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The appendix's ignored buffer symbol
motivates this model; the cited pages contain neither the slide model nor the distance theorem. -/
def moves {A : Type*} : Nat → List (Option A) → List (Option A) → Prop
  | 0,w,v => w=v | n+1,w,v => ∃ u, Slide w u ∧ moves n u v

/-- **The stable packed form has minimum slide distance equal to its initial pair count.**
For any finite block, place all logical cells first, in their old order, and every hole
at the right. A schedule of exactly the stated length reaches that form. Allowing moves
in the opposite direction cannot yield a shorter schedule.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Appendix 1.A, buffer-zone encoding, pp. 36–37,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The appendix's ignored buffer symbol
motivates this model; the cited pages contain neither the slide model nor the distance theorem.
The classical core is in H. Eriksson, K. Eriksson and J. Sjöstrand, *Expected number of inversions
after a sequence of random adjacent transpositions*, arXiv:math/0411197v1 (2004), §2, p. 2: the
shortest walk of adjacent transpositions from the identity to a permutation $\pi$ has length
$\operatorname{inv}(\pi)$. That passage concerns permutations of distinct symbols; the version
here, for words of holes and live cells with slides in either direction, is derived here. -/
theorem distance {A : Type*} (w : List (Option A)) :
    let packed := (w.filterMap id).map some ++ List.replicate (w.countP Option.isNone) none
    moves (debt w) w packed ∧ ∀ n, moves n w packed → debt w≤n := by
  have lift (b : Option A) (n : Nat) (u v : List (Option A)) (h : moves n u v) :
      moves n (b::u) (b::v) := by
    induction n generalizing u with
    | zero => change u=v at h; cases h; rfl
    | succ n ih => obtain ⟨s,f,g⟩ := h; refine ⟨b::s,?_,ih _ g⟩
                   cases f with | right l a r => exact .right (b::l) a r
                                | left l a r => exact .left (b::l) a r
  have cat (m n : Nat) (u v z : List (Option A)) (h : moves m u v) (g : moves n v z) :
      moves (m+n) u z := by
    induction m generalizing u with
    | zero => change u=v at h; simpa [h] using g
    | succ m ih => obtain ⟨s,f,h'⟩ := h; rw [Nat.succ_add]; exact ⟨s,f,ih _ h'⟩
  have push (u : List A) (r : List (Option A)) : moves u.length (none::(u.map some++r))
      (u.map some++none::r) := by
    induction u with
    | nil => rfl
    | cons a u ih => exact ⟨_,.right [] a _,lift (some a) _ _ _ ih⟩
  have generate (u : List (Option A)) : moves (debt u) u
      ((u.filterMap id).map some++List.replicate (u.countP Option.isNone) none) := by
    induction u with
    | nil => rfl
    | cons b u ih => cases b with
      | some a => simpa [debt] using lift (some a) _ _ _ ih
      | none =>
        have h := cat _ _ _ _ _ (lift none _ _ _ ih) (push (u.filterMap id) _)
        rw [Nat.add_comm] at h
        simpa [debt,List.replicate_succ] using h
  have law (l : List (Option A)) (a : A) (r) :
      debt (l++none::some a::r)=debt (l++some a::none::r)+1 := by
    induction l with
    | nil => simp [debt]; omega
    | cons b l ih => cases b <;> simp [debt,List.filterMap_append,ih]; omega
  have lower (n : Nat) (u v : List (Option A)) (h : moves n u v) : debt u ≤ n+debt v := by
    induction n generalizing u with
    | zero => change u=v at h; simp [h]
    | succ n ih => obtain ⟨s,f,g⟩ := h; have := ih _ g
                   cases f with
                   | right l a r => have := law l a r; omega
                   | left l a r => have := law l a r; omega
  have clean (u : List A) (k : Nat) : debt (u.map some++List.replicate k (none : Option A))=0 := by
    induction u with
    | nil => induction k <;> simp_all [debt,List.replicate_succ]
    | cons a u ih => simpa [debt] using ih
  exact ⟨generate w,fun n h => by simpa [clean] using lower n _ _ h⟩

end HolePacking
