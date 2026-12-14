/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Ordinal calibration from constant-composition decoding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines the fractional Hamming distance. The inference of a
common cost scale from constant-composition block rankings is local.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.CompositionDecoderScale

private abbrev Panel (I : Type*) := List ((I × I) × I)
private def balanced {I : Type*} (P : Panel I) :=
  (P.map (fun z ↦ z.1.1)).Perm (P.map (fun z ↦ z.1.2))
private def value {I : Type*} (f : I → I → ℝ) (P : Panel I) :=
  (P.map (fun z ↦ f z.1.1 z.2 - f z.1.2 z.2)).sum
private def flip {I : Type*} (P : Panel I) : Panel I :=
  P.map (fun z ↦ ((z.1.2,z.1.1),z.2))
private def copies {I : Type*} (P : Panel I) : ℕ → Panel I
  | 0 => []
  | n+1 => P ++ copies P n
private def times {I : Type*} (P : Panel I) : ℤ → Panel I
  | .ofNat n => copies P n
  | .negSucc n => copies (flip P) (n+1)

private theorem addVal {I : Type*} (f : I → I → ℝ) (P Q : Panel I) :
    value f (P ++ Q) = value f P + value f Q := by simp [value]

private theorem addBal {I : Type*} {P Q : Panel I} (p : balanced P) (q : balanced Q) :
    balanced (P ++ Q) := by simpa [balanced] using p.append q

private theorem repVal {I : Type*} (f : I → I → ℝ) (P : Panel I) (k : ℤ) :
    value f (times P k) = k * value f P := by
  have nat (Q : Panel I) (n : ℕ) : value f (copies Q n) = n * value f Q := by
    induction n with
    | zero => simp [copies,value]
    | succ n ih => rw [copies,addVal,ih]; push_cast; ring
  have neg : value f (flip P) = -value f P := by
    induction P with
    | nil => simp [value,flip]
    | cons x P ih =>
      change (f x.1.2 x.2-f x.1.1 x.2)+value f (flip P) = -(_+value f P)
      rw [ih]; ring
  cases k with
  | ofNat n => exact nat P n
  | negSucc n => simp [times,nat,neg,Int.cast_negSucc]; ring

private theorem repBal {I : Type*} {P : Panel I} (p : balanced P) (k : ℤ) :
    balanced (times P k) := by
  have nat {Q : Panel I} (h : balanced Q) (n : ℕ) : balanced (copies Q n) := by
    induction n with
    | zero => exact List.Perm.refl []
    | succ n ih => exact addBal h ih
  cases k with
  | ofNat n => exact nat p n
  | negSucc n => apply nat; simpa [balanced,flip,List.map_map,Function.comp_def] using p.symm

private theorem ratios (x y A B : ℝ) (pa : 0 < A) (pb : 0 < B)
    (agree : ∀ (n : ℕ) (k : ℤ), (n : ℝ) * x ≤ k * A ↔ (n : ℝ) * y ≤ k * B) : x / A = y / B := by
  have cuts (q : ℚ) : x/A ≤ q ↔ y/B ≤ q := by
    have pos : (0:ℝ)<q.den := by exact_mod_cast q.den_pos
    rw [Rat.cast_def,div_le_div_iff₀ pa pos,div_le_div_iff₀ pb pos]
    simpa only [mul_comm x,mul_comm y] using agree q.den q.num
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨q,l,r⟩ := exists_rat_btwn h; exact (not_le_of_gt r) ((cuts q).mp l.le)
  · obtain ⟨q,l,r⟩ := exists_rat_btwn h; exact (not_le_of_gt r) ((cuts q).mpr l.le)

private def swapTest {I : Type*} (a b y z : I) : Panel I := [((a,b),y),((b,a),z)]
private theorem swapBal {I : Type*} (a b y z : I) : balanced (swapTest a b y z) :=
  List.Perm.swap b a []

/-- **All constant-composition block rankings fix the symmetric decoding scale.**
On any alphabet take a real substitution cost $C$ and a symmetric real dissimilarity
$D$, both zero on the diagonal. Fix an anchor $o$ and a letter $a$ with $D(a,o)>0$.
A comparison consists of two candidate words and one received word of the same finite
length, displayed together coordinate by coordinate. The candidates must be permutations
of each other. At every length, the two additive scores give exactly the same weak
order on these comparisons, ties included, if and only if the symmetric part of $C$
is a single positive multiple of $D$ and the skew part is the difference of label
offsets. The offsets relative to the anchor are given by half the difference of its
two directed costs. No input frequencies or word length are fixed across experiments.
There is no triangle inequality assumption. A diagonal-normalized negative log channel
likelihood is one possible $C$; the statement concerns actual rankings, not known costs
of entire blocks or just the ranks of single substitutions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines fractional Hamming distance on equal-length words.
The rigidity from weak comparisons of words of identical composition for general additive scores
is proved here. -/
theorem ranking {I : Type*} (C D : I → I → ℝ) (o a : I) (zeroC : ∀ i, C i i = 0)
    (zeroD : ∀ i, D i i = 0) (symm : ∀ i j, D i j = D j i) (pos : 0 < D a o) :
    let diff := fun (f : I → I → ℝ) (w : List ((I × I) × I)) ↦
      (w.map (fun z ↦ f z.1.1 z.2 - f z.1.2 z.2)).sum
    (∀ w, (w.map (fun z ↦ z.1.1)).Perm (w.map (fun z ↦ z.1.2)) →
      (diff C w ≤ 0 ↔ diff D w ≤ 0)) ↔
      ∃ s : ℝ, 0 < s ∧ ∀ i j, C i j = s*D i j +
        (C i o - C o i)/2 - (C j o - C o j)/2 := by
  intro diff; constructor
  · intro agree
    let R := swapTest a o o a
    have rp : 0 < value D R := by
      simp [R,swapTest,value,zeroD,symm o a]; linarith
    have cp : 0 < value C R := by
      apply lt_of_not_ge; intro h; exact (not_le_of_gt rp) ((agree R (swapBal ..)).mp h)
    let s := value C R/value D R
    have scale (P) (bp : balanced P) : value C P = s * value D P := by
      have T (n : ℕ) (k : ℤ) := agree (times P n ++ times R (-k))
        (addBal (repBal bp n) (repBal (swapBal a o o a) (-k)))
      have ratio := ratios (value C P) (value D P) _ _ cp rp (by
        intro n k; specialize T n k; change (value C _ ≤ 0 ↔ value D _ ≤ 0) at T
        simp only [addVal,repVal,Int.cast_natCast,Int.cast_neg,neg_mul] at T
        constructor <;> intro e
        · have t := T.mp (by linarith only [e]); linarith only [t]
        · have t := T.mpr (by linarith only [e]); linarith only [t])
      have e := (div_eq_div_iff cp.ne' rp.ne').mp ratio
      dsimp [s]; field_simp [rp.ne']; linarith only [e]
    have corner (i j) := scale (swapTest i o j o) (swapBal ..)
    have back (j) := scale (swapTest j o o j) (swapBal ..)
    simp only [value,swapTest,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      zeroC,zeroD,sub_zero,add_zero,zero_sub] at corner back
    refine ⟨s,div_pos cp rp,?_⟩; intro i j
    have e := corner i j; have hi := back i; have hj := back j
    rw [symm o i] at hi; rw [symm o j] at hj e
    linarith only [e,hi,hj]
  · rintro ⟨s,sp,eq⟩ w bal
    let v := fun i ↦ (C i o-C o i)/2
    have gen (P : Panel I) : value C P = s*value D P +
        ((P.map (fun z ↦ v z.1.1)).sum-(P.map (fun z ↦ v z.1.2)).sum) := by
      induction P with
      | nil => simp [value]
      | cons x P ih =>
        change (C x.1.1 x.2-C x.1.2 x.2)+value C P=_
        rw [eq x.1.1 x.2,eq x.1.2 x.2,ih]; simp only [value,v,List.map_cons,List.sum_cons]; ring
    have same := (bal.map v).sum_eq
    simp only [List.map_map,Function.comp_def] at same
    change value C w ≤ 0 ↔ value D w ≤ 0
    rw [gen,same,sub_self,add_zero]
    simpa only [mul_zero] using (mul_le_mul_iff_right₀ sp (b := value D w) (c := 0))

end MathlibExt.InformationTheory.CompositionDecoderScale
