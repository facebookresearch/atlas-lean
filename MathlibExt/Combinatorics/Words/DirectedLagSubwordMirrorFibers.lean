/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-! # Finite binary words from oriented unequal-letter lag counts -/

@[expose] public section
namespace LagWord
open Polynomial

/-- **Encode the positions of one selected bit by a polynomial with coefficients zero and one.**
The first position is the constant coefficient. Repeated occurrences contribute
at different degrees.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The position polynomial is local. Defined here. -/
noncomputable def mark (bit : Bool) : List Bool → Polynomial ℤ
  | [] => 0
  | b::w => (if b=bit then 1 else 0)+X*mark bit w

/-- **The two products record both directions of unequal-letter comparisons at every lag.**
For a length-$n$ word the coefficient at $n-1+d$ in the first product counts
zeroes followed $d$ positions later by ones; the second reverses the bit roles.
All positions are linear, not cyclic. Counts are of position pairs, not distinct
subsequences.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
finite word positions. The directed lag report is local. Defined here. -/
noncomputable def report (w : List Bool) :=
  (mark true w*mark false w.reverse,mark false w*mark true w.reverse)

/-- **Equal directed lag reports mean equality or simultaneous reversal and complementation.**
The length is specified. Neither global complement alone nor reversal alone
necessarily preserves the readings. For every binary reference word the only
possible rival is its reverse complement, which always fits. They are distinct
unless the original word was already fixed by that operation. Constant words
and an empty word are allowed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
words. The complete directed-lag ambiguity is local. Proved here. -/
theorem identify (u v : List Bool) (len : u.length = v.length) :
    report u=report v ↔ u=v ∨ u=v.reverse.map Bool.not := by
  let rect : Nat → Polynomial ℤ := Nat.rec 0 (fun _ r => 1+X*r)
  have total w : mark true w+mark false w=rect w.length := by
    induction w with
    | nil => simp [mark,rect]
    | cons b w ih =>
      change _=1+X*rect w.length; rw [←ih]; cases b <;> simp [mark] <;> ring
  have under w b : mark b (w.map Bool.not)=mark (!b) w := by
    induction w with
    | nil => rfl
    | cons c w ih => cases b <;> cases c <;> simp [mark,ih]
  have decode w z (size : w.length=z.length) (eq : mark true w=mark true z) : w=z := by
    induction w generalizing z with
    | nil => simpa using size.symm
    | cons a w ih =>
      cases z with
      | nil => simp at size
      | cons b z =>
        have at0 := congrArg (fun t : Polynomial ℤ => t.coeff 0) eq
        have ab : a=b := by
          cases a <;> cases b <;> first | rfl | (simp [mark] at at0)
        subst b; congr 1; apply ih _ (by simpa using size)
        have e := add_left_cancel (show _+X*mark true w=_+X*mark true z from eq)
        exact mul_left_cancel₀ X_ne_zero e
  cases size : u.length with
  | zero =>
    have a := List.eq_nil_of_length_eq_zero size
    have b := List.eq_nil_of_length_eq_zero (len ▸ size); simp [a,b]
  | succ k =>
    have nz : rect u.length≠0 := by
      rw [size]; intro eq; have e := congrArg (fun t : Polynomial ℤ => t.coeff 0) eq
      simp [rect] at e
    let U : Polynomial ℤ :=mark true u; let Ur:=mark true u.reverse
    let V:=mark true v; let Vr:=mark true v.reverse
    let S:=rect u.length
    have sumU : mark false u=S-U := by dsimp [S,U]; linear_combination total u
    have sumV : mark false v=S-V := by dsimp [S,V]; rw [len]; linear_combination total v
    have sumR : mark false u.reverse=S-Ur := by
      dsimp [Ur,S]; have e := total u.reverse; rw [List.length_reverse] at e; linear_combination e
    have sumT : mark false v.reverse=S-Vr := by
      dsimp [Vr,S]; have e := total v.reverse; rw [List.length_reverse,←len] at e
      linear_combination e
    constructor
    · intro e; have a := congrArg Prod.fst e; have b := congrArg Prod.snd e
      change U*mark false u.reverse=V*mark false v.reverse at a
      change mark false u*Ur=mark false v*Vr at b; rw [sumR,sumT] at a; rw [sumU,sumV] at b
      have diff : U-Ur=V-Vr := by apply mul_left_cancel₀ nz; linear_combination a-b
      have prod : (U-V)*(S-Ur-V)=0 := by linear_combination a-V*diff
      rcases mul_eq_zero.mp prod with z|z
      · exact Or.inl (decode _ _ len (sub_eq_zero.mp z))
      · right; apply decode _ _ (by simp [len]); rw [under]; change U=mark false v.reverse
        rw [sumT]; linear_combination -z+diff
    · rintro (rfl|rfl); · rfl
      simp only [report,under,←List.map_reverse,List.reverse_reverse,Bool.not_true,Bool.not_false]
      exact Prod.ext (mul_comm ..) (mul_comm ..)

/-- **With three occurring letters, the binary projection reports identify every symbol exactly.**
For each symbol separately mark occurrences of that symbol with one and every
other position with zero. The competing word has the same length, and every one
of its directed binary lag reports agrees with the corresponding reference report.
If the reference uses at least three different symbols, the words coincide;
the reversal and complement ambiguity of individual projections cannot persist.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
words on a finite alphabet. The joint projection rigidity is local. Proved here. -/
theorem alphabet {I : Type*} [DecidableEq I] (u v : List I) (len : u.length = v.length)
    (three : ∀ a b : I, ∃ c ∈ u, c ≠ a ∧ c ≠ b)
    (obs : ∀ c : I,report (v.map (fun i => decide (i=c)))=report (u.map (fun i => decide (i=c)))) :
    u=v := by
  let row := fun c (l : List I) => l.map (fun i => decide (i=c))
  have same c : row c v=row c u ∨ row c v=(row c u).reverse.map Bool.not :=
    (identify _ _ (by simp [row,len])).1 (obs c)
  apply List.ext_getElem len; intro i iu iv; by_contra diff
  let a := u[i]; let b := v[i]
  have flip c (h : decide (v[i]=c)≠decide (u[i]=c)) : row c v=(row c u).reverse.map Bool.not := by
    apply (same c).resolve_left; intro e; apply h
    have k := congrArg (fun x : List Bool => x[i]?) e; simpa [row,iu,iv] using k
  have fa := flip a (by simp [a,Ne.symm diff]); have fb := flip b (by simp [b,diff])
  obtain ⟨c,cm,ca,cb⟩ := three a b
  obtain ⟨j,jm,hit⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr cm)
  have jv : j<v.length := by simpa [len] using jm
  have atA := congrArg (fun w : List Bool => w[j]?) fa
  have atB := congrArg (fun w : List Bool => w[j]?) fb
  simp only [row,←List.map_reverse,List.getElem?_map,List.getElem?_eq_getElem jv,
    List.getElem?_eq_getElem jm,Option.map_some,List.map_map,hit] at atA atB
  simp_all [a,b]

end LagWord
