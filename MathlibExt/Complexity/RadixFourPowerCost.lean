/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Charging the reusable two-bit modular-power table -/

@[expose] public section
namespace WindowPower

/-- **Read a list of bit pairs as a base-four suffix of an existing exponent.**
The high bit of each pair comes first. Zero pairs, including leading pairs, are retained
when counting the work. A leading zero can pad an odd-length binary representation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7 exercises, Exercise 2 and hint, p. 132,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This groups the binary exponent in the
repeated-squaring hint into windows. -/
def exponent (e : Nat) : List (Bool × Bool) → Nat
  | [] => e | (h,l)::w => exponent (4*e+2*h.toNat+l.toNat) w

/-- **Run the ordinary binary scan on the same paired input, charging each product.**
A bit squares the current residue and only a one bit additionally multiplies by the base.
The incoming pair consists of the current residue and the number of products already used.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7 exercises, Exercise 2 and hint, p. 132,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is binary repeated squaring from
the hint with an explicit operation count. -/
def binary {R : Type*} [Monoid R] (a : R) (r : R × Nat) : List (Bool × Bool) → R × Nat
  | [] => r
  | (h,l)::w =>
    let x := r.1*r.1; let y := if h then x*a else x; let z := y*y
    binary a (if l then z*a else z,r.2+2+h.toNat+l.toNat) w

/-- **Scan by bit pairs with two squarings and at most one table multiplication per pair.**
The two precomputed entries supplied by the caller are the square and cube of the base.
No lookup multiplies for a zero digit. Table construction is charged once, separately
from the squarings and products in this scan.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7 exercises, Exercise 2 and hint, p. 132,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is a two-bit-window refinement of
the exercise's suggested algorithm. -/
def window {R : Type*} [Monoid R] (a square cube : R) (r : R × Nat) :
    List (Bool × Bool) → R × Nat
  | [] => r
  | (h,l)::w =>
    let x := r.1*r.1; let z := x*x
    let y := match h,l with
      | false,false => z | false,true => z*a | true,false => z*square | true,true => z*cube
    window a square cube (y,r.2+2+(h || l).toNat) w

/-- **A pair of two one bits recovers exactly one modular product of the table setup.**
Work modulo any positive modulus, count just modular products, and charge two products to
compute and retain the square and cube. Both scans return the same modular power. Including
the setup, the window scan uses no more products precisely when the input contains at least
two pairs of the form eleven. Equality occurs at exactly two, including any leading padding.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7 exercises, Exercise 2 and hint, p. 132,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source requests polynomial-time
modular powering. This exact product-count comparison is for the given two scans; it is not a
bit-level runtime comparison. -/
theorem breakEven (m : Nat) (a : ZMod (m + 1)) (w : List (Bool × Bool)) :
    let s := a*a; let c := s*a
    let b := binary a (1,0) w; let t := window a s c (1,2) w
    b.1=a^(exponent 0 w) ∧ t.1=b.1 ∧ t.2+w.count (true,true)=b.2+2 ∧
    (t.2 ≤ b.2 ↔ 2 ≤ w.count (true,true)) ∧ (t.2=b.2 ↔ w.count (true,true)=2) := by
  have law (u : List (Bool × Bool)) (e i j : Nat) :
      let b := binary a (a^e,i) u; let t := window a (a*a) (a*a*a) (a^e,j) u
      b.1=a^(exponent e u) ∧ t.1=b.1 ∧ t.2+u.count (true,true)+i=b.2+j := by
    induction u generalizing e i j with
    | nil => simp [binary,window,exponent]; omega
    | cons p u ih =>
      rcases p with ⟨h,l⟩
      have pairEq (x : Nat) : a^(4*x)=(a^x*a^x)*(a^x*a^x) := by
        rw [Nat.mul_comm,pow_mul]; ring
      let d := 4*e+2*h.toNat+l.toNat
      let sq := a^e*a^e
      let mid := if h then sq*a else sq
      have hw : (match h,l with
        | false,false => sq*sq | false,true => sq*sq*a
        | true,false => sq*sq*(a*a) | true,true => sq*sq*(a*a*a))=a^d := by
        cases h <;> cases l <;> simp [d,sq,pow_add,pairEq] <;> ring
      have hb : (if l then mid*mid*a else mid*mid)=a^d := by
        cases h <;> cases l <;> simp [d,mid,sq,pow_add,pairEq] <;> ring
      let ib := i+2+h.toNat+l.toNat; let jw := j+2+(h || l).toNat
      obtain ⟨e₁,e₂,cost⟩ := ih d ib jw
      change (binary a (_,ib) u).1=_ ∧ (window a _ _ (_,jw) u).1=_ ∧ _
      simp only [window,binary,exponent] at *
      dsimp [mid,sq] at hb hw
      rw [hw,hb]; refine ⟨e₁,e₂,?_⟩
      cases h <;> cases l <;> simp [ib,jw] at cost ⊢ <;> omega
  have h := law w 0 0 2; simp only [pow_zero,Nat.add_zero] at h
  exact ⟨h.1,h.2.1,h.2.2,by omega,by omega⟩

end WindowPower
