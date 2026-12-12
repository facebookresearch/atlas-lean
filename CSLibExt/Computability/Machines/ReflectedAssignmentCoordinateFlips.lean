/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! # The coordinate profile of a reflected enumeration -/

@[expose] public section
namespace ReflectedScan

/-- **List binary assignments recursively, reflecting the order in the second half.**
The orientation bit selects which high bit is listed first. The inner forward half always
starts with the all-false suffix; its last suffix is the first of the reflected half.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.2, Example 4.6, p. 78, <https://theory.cs.princeton.edu/complexity/book.pdf>. This
gives a concrete alternative order for the source's assignment enumeration. -/
def rows : Nat → Bool → List (List Bool)
  | 0,_ => [[]] | n+1,b => (rows n false).map (b::·) ++ (rows n true).map ((!b)::·)

/-- **Scan a column of observed bits, carrying its current bit and charging every flip.**
The result gives the last bit and the total count including the transition from the
supplied initial bit to the first observed bit. The empty scan leaves both unchanged.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.2, Example 4.6, p. 78, <https://theory.cs.princeton.edu/complexity/book.pdf>. This
provides per-coordinate accounting for the reflected order. -/
def scan (x : Bool) : List Bool → Bool × Nat
  | [] => (x,0)
  | a::s => let p := scan a s; (p.1,(x ^^ a).toNat+p.2)

/-- **Every assignment occurs once, and coordinate $j$ changes exactly $2^j$ times.**
Number coordinates from the outermost bit starting at zero. An external starting value
adds one flip precisely when it differs from the first listed bit. The last listed bit is
the complement of the initial high bit for coordinate zero, and false for the other
coordinates. No transition closing the list back to its beginning is counted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.2, Example 4.6, p. 78, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
text cycles through all assignments but does not specify this ordering or these coordinate
counts. Here the counts follow from the matching reflected boundary. -/
theorem profile (n : Nat) (b : Bool) :
    (rows n b).Nodup ∧ (∀ w, w ∈ rows n b ↔ w.length=n) ∧
    ∀ j<n, ∀ x, scan x ((rows n b).map (fun w => w[j]?.getD false))=
      ((if j=0 then !b else false),(x ^^ (if j=0 then b else false)).toNat+2^j) := by
  have cat (x : Bool) (u v : List Bool) : scan x (u++v)=
      ((scan (scan x u).1 v).1,(scan x u).2+(scan (scan x u).1 v).2) := by
    induction u generalizing x with
    | nil => simp [scan]
    | cons a u ih => simp [scan,ih,Nat.add_assoc]
  have rep (x y : Bool) (k : Nat) : scan x (List.replicate (k+1) y)=(y,(x ^^ y).toNat) := by
    induction k generalizing x with
    | zero => simp [scan]
    | succ k ih => rw [List.replicate_succ,scan,ih]; simp
  have live (m : Nat) (a : Bool) : (rows m a).length=2^m := by
    induction m generalizing a <;> simp_all [rows,pow_succ]; omega
  have col (x y : Bool) (m : Nat) (a : Bool) :
      scan x (List.replicate (rows m a).length y)=(y,(x ^^ y).toNat) := by
    rw [live]; obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : 2^m≠0)
    rw [e]; exact rep x y k
  induction n generalizing b with
  | zero => simp [rows]
  | succ n ih =>
    obtain ⟨nf,mf,pf⟩ := ih false; obtain ⟨nt,mt,pt⟩ := ih true
    constructor
    · simp [rows,List.nodup_append,List.Nodup.map List.cons_injective nf,
          List.Nodup.map List.cons_injective nt]
    constructor
    · intro w; cases w with
      | nil => simp [rows]
      | cons a w => cases a <;> cases b <;> simp [rows,mf,mt]
    · intro j hj x; cases j with
      | zero => cases b <;> simp [rows,List.map_map,Function.comp_def,cat,col]
      | succ j =>
        have h : j<n := by omega
        cases j with
        | zero => cases x <;> simp [rows,List.map_map,Function.comp_def,cat,pf 0 h,pt 0 h]
        | succ j => cases x <;>
            simp [rows,List.map_map,Function.comp_def,cat,pf (j+1) h,pt (j+1) h,pow_succ] <;> omega

end ReflectedScan
