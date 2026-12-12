/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Computation.Translations
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace MetaMathlibExt
namespace EulerPeriods

open GenContFract
private def rad (b : Bool) (k : ℤ) := (3*k+(if b then 1 else -1))^2+(4*k+(if b then 1 else -1))^2
private def start (b : Bool) (k : ℤ) := if b then 5*k+1 else 5*k-2
private def len (b : Bool) : ℕ := if b then 3 else 5
private instance nonzeroLen (b : Bool) : NeZero (len b) := ⟨by cases b <;> decide⟩
private def digit (b : Bool) (k : ℤ) (i : Fin (len b)) : ℤ :=
  if i.val+1=len b then 2*start b k else if b then 2 else 1
private def offs (b : Bool) (k : ℤ) : Fin (len b) → ℤ := match b with
  | false => ![5*k-2,k,3*k-1,k,5*k-2]
  | true => ![5*k+1,3*k+1,5*k+1]
private def den (b : Bool) (k : ℤ) : Fin (len b) → ℤ := match b with
  | false => ![6*k-2,4*k-1,4*k-1,6*k-2,1]
  | true => ![4*k+1,4*k+1,1]
private lemma dataAt (b : Bool) {k : ℤ} (hk : 1 ≤ k) (i : Fin (len b)) :
    let a := start b k; let m := offs b k
  let q := den b k; let f := digit b k
    0<q i ∧ f i*q i≤a+m i ∧ a+m i+1≤(f i+1)*q i ∧
      m (i+1)=f i*q i-m i ∧ q i*q (i+1)=rad b k-m (i+1)^2 := by
  cases b
  · fin_cases i
    · change 0<(6*k-2) ∧ 1*(6*k-2)≤(5*k-2)+(5*k-2) ∧
        (5*k-2)+(5*k-2)+1≤(1+1)*(6*k-2) ∧ k=1*(6*k-2)-(5*k-2) ∧
        (6*k-2)*(4*k-1)=((3*k-1)^2+(4*k-1)^2)-k^2
      refine ⟨by nlinarith,by nlinarith,by nlinarith,by ring,by ring⟩
    · change 0<(4*k-1) ∧ 1*(4*k-1)≤(5*k-2)+k ∧
        (5*k-2)+k+1≤(1+1)*(4*k-1) ∧ (3*k-1)=1*(4*k-1)-k ∧
        (4*k-1)*(4*k-1)=((3*k-1)^2+(4*k-1)^2)-(3*k-1)^2
      refine ⟨by nlinarith,by nlinarith,by nlinarith,by ring,by ring⟩
    · change 0<(4*k-1) ∧ 1*(4*k-1)≤(5*k-2)+(3*k-1) ∧
        (5*k-2)+(3*k-1)+1≤(1+1)*(4*k-1) ∧ k=1*(4*k-1)-(3*k-1) ∧
        (4*k-1)*(6*k-2)=((3*k-1)^2+(4*k-1)^2)-k^2
      refine ⟨by nlinarith,by nlinarith,by nlinarith,by ring,by ring⟩
    · change 0<(6*k-2) ∧ 1*(6*k-2)≤(5*k-2)+k ∧
        (5*k-2)+k+1≤(1+1)*(6*k-2) ∧ (5*k-2)=1*(6*k-2)-k ∧
        (6*k-2)*1=((3*k-1)^2+(4*k-1)^2)-(5*k-2)^2
      refine ⟨by nlinarith,by nlinarith,by nlinarith,by ring,by ring⟩
    · change 0<1 ∧ (2*(5*k-2))*1≤(5*k-2)+(5*k-2) ∧
        (5*k-2)+(5*k-2)+1≤((2*(5*k-2))+1)*1 ∧ (5*k-2)=(2*(5*k-2))*1-(5*k-2) ∧
        1*(6*k-2)=((3*k-1)^2+(4*k-1)^2)-(5*k-2)^2
      refine ⟨by nlinarith,by nlinarith,by nlinarith,by ring,by ring⟩
  · fin_cases i
    · change 0<(4*k+1) ∧ 2*(4*k+1)≤(5*k+1)+(5*k+1) ∧
        (5*k+1)+(5*k+1)+1≤(2+1)*(4*k+1) ∧ (3*k+1)=2*(4*k+1)-(5*k+1) ∧
        (4*k+1)*(4*k+1)=((3*k+1)^2+(4*k+1)^2)-(3*k+1)^2
      refine ⟨by nlinarith,by nlinarith,by nlinarith,by ring,by ring⟩
    · change 0<(4*k+1) ∧ 2*(4*k+1)≤(5*k+1)+(3*k+1) ∧
        (5*k+1)+(3*k+1)+1≤(2+1)*(4*k+1) ∧ (5*k+1)=2*(4*k+1)-(3*k+1) ∧
        (4*k+1)*1=((3*k+1)^2+(4*k+1)^2)-(5*k+1)^2
      refine ⟨by nlinarith,by nlinarith,by nlinarith,by ring,by ring⟩
    · change 0<1 ∧ (2*(5*k+1))*1≤(5*k+1)+(5*k+1) ∧
        (5*k+1)+(5*k+1)+1≤((2*(5*k+1))+1)*1 ∧ (5*k+1)=(2*(5*k+1))*1-(5*k+1) ∧
        1*(4*k+1)=((3*k+1)^2+(4*k+1)^2)-(5*k+1)^2
      refine ⟨by nlinarith,by nlinarith,by nlinarith,by ring,by ring⟩
private lemma dataStart (b : Bool) {k : ℤ} (hk : 1 ≤ k) :
    0≤start b k ∧ (start b k)^2<rad b k ∧ rad b k<(start b k+1)^2 ∧
    den b k 0=rad b k-(start b k)^2 ∧ offs b k 0=start b k := by
  cases b <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> dsimp [start,rad,den,offs] <;> nlinarith
private def idx (b : Bool) (n : ℕ) : Fin (len b) := Fin.ofNat (len b) n
private lemma idxSucc (b : Bool) (n : ℕ) : idx b (n+1)=idx b n+1 := by
  apply Fin.ext; simp [idx,Fin.add_def,Nat.add_mod]
private lemma allDigits (b : Bool) {k : ℤ} (hk : 1 ≤ k) :
    let r := Real.sqrt (rad b k); ⌊r⌋=start b k ∧ ∀ n : ℕ,
      (GenContFract.of r).s.get? n=some ⟨1,(digit b k (idx b n):ℝ)⟩ := by
  let r := Real.sqrt (rad b k); let a := start b k; let m := offs b k
  let q := den b k; let f := digit b k
  let v (i : Fin (len b)) := (r+m i)/q i
  obtain ⟨ha,lb,ub,q0,m0⟩ := dataStart b hk
  have rr : r^2=(rad b k:ℝ) := Real.sq_sqrt (by exact_mod_cast ((sq_nonneg _).trans lb.le))
  have A : (a:ℝ)<r := by
    have h : (a:ℝ)^2<rad b k := by exact_mod_cast lb
    have nn : 0≤r := Real.sqrt_nonneg _
    nlinarith
  have B : r<(a:ℝ)+1 := by
    have h : (rad b k:ℝ)<((a:ℝ)+1)^2 := by exact_mod_cast ub
    have h' : (0:ℝ)≤a := by exact_mod_cast ha
    nlinarith
  have fl : ⌊r⌋=a := Int.floor_eq_iff.mpr ⟨A.le,B⟩
  have Q (i) : 0<(q i:ℝ) := by exact_mod_cast (dataAt b hk i).1
  have bounds (i) : (f i:ℝ)<v i ∧ v i<(f i:ℝ)+1 := by
    obtain ⟨_,lo,hi,_,_⟩ := dataAt b hk i; change _<(r+m i)/q i ∧ (r+m i)/q i<_
    rw [lt_div_iff₀ (Q i),div_lt_iff₀ (Q i)]; constructor
    · have h : (f i:ℝ)*q i≤a+m i := by exact_mod_cast lo
      linarith
    · have h : (a:ℝ)+m i+1≤(f i+1:ℝ)*q i := by exact_mod_cast hi
      linarith
  have floor (i) : ⌊v i⌋=f i := Int.floor_eq_iff.mpr ⟨(bounds i).1.le,(bounds i).2⟩
  have stream (n : ℕ) : IntFractPair.stream r (n+1)=some (IntFractPair.of (v (idx b n))) := by
    induction n with
    | zero =>
      have e : (Int.fract r)⁻¹=v 0 := by
        rw [Int.fract,fl]; dsimp only [v]; change (r-a)⁻¹=(r+offs b k 0)/den b k 0
        rw [m0]; apply (eq_div_iff (Q 0).ne').mpr
        have D : (den b k 0:ℝ)=rad b k-(a:ℝ)^2 := by exact_mod_cast q0
        have pos := sub_pos.mpr A; rw [D,←rr]; field_simp; ring
      have ne : Int.fract r≠0 := by rw [Int.fract,fl]; linarith
      have H := IntFractPair.stream_succ_of_some (IntFractPair.stream_zero r) ne
      change IntFractPair.stream r 1=some (IntFractPair.of (Int.fract r)⁻¹) at H
      rw [e] at H; exact H
    | succ n ih =>
      let i := (idx b n); let j := i+1
      obtain ⟨_,_,_,M,Q'⟩ := dataAt b hk i
      have mE : (m j:ℝ)=(f i:ℝ)*q i-m i := by exact_mod_cast M
      have qE : (q i:ℝ)*q j=(rad b k:ℝ)-(m j:ℝ)^2 := by exact_mod_cast Q'
      have fr : Int.fract (v i)=v i-f i := by rw [Int.fract,floor]
      have ne : Int.fract (v i)≠0 := by rw [fr]; exact (sub_pos.mpr (bounds i).1).ne'
      have mv : (Int.fract (v i))⁻¹=v j := by
        rw [fr]; apply inv_eq_of_mul_eq_one_right
        dsimp only [v]; field_simp [(Q i).ne',(Q j).ne']; nlinarith only [rr,qE,
          congrArg (fun x : ℝ => x*(r+m j)) mE]
      have E := IntFractPair.stream_succ_of_some ih ne
      change IntFractPair.stream r (n+1+1)=some (IntFractPair.of (Int.fract (v i))⁻¹) at E
      rw [mv] at E; rw [idxSucc]; exact E
  refine ⟨fl,?_⟩; intro n
  have e := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (stream n)
  simpa only [IntFractPair.of,floor] using e
private lemma pellMin (b : Bool) {k : ℤ} (hk : 1 ≤ k) :
    let d := rad b k; let p := if b then 25*k+7 else 25*k-7
    p^2-d*5^2= -1 ∧ ∀ x y : ℤ,0<x → 0<y → x^2-d*y^2= -1 → 5≤y ∧ p≤x := by
  let p := if b then 25*k+7 else 25*k-7; let d := rad b k
  have id : p^2-d*5^2= -1 := by cases b <;> simp [p,d,rad] <;> ring
  have big : 18≤p := by cases b <;> simp [p] <;> omega
  refine ⟨id,?_⟩; intro x y hx hy H; change x^2-d*y^2= -1 at H
  have bound : 5≤y := by
    by_contra! small; have Y := pow_le_pow_left₀ hy.le (show y≤4 by omega) 2
    have eq : (p*y)^2-(5*x)^2=25-y^2 := by linear_combination y^2*id-25*H
    have pos : 18≤p*y := by nlinarith [mul_nonneg (show 0≤p by omega) (show 0≤y-1 by omega)]
    have lo : 5*x<p*y := by
      by_contra! z; nlinarith [mul_nonneg (sub_nonneg.mpr z) (show 0≤5*x+p*y by omega)]
    have h := mul_nonneg (show 0≤p*y-5*x-1 by omega) (show 0≤p*y+5*x-1 by omega)
    nlinarith only [h,pos,eq,sq_nonneg y]
  refine ⟨bound,?_⟩; have dp : 0≤d := by dsimp [d,rad]; positivity
  by_contra! z
  nlinarith [mul_nonneg dp (sub_nonneg.mpr (pow_le_pow_left₀ (by decide : (0:ℤ)≤5) bound 2)),
    mul_pos (sub_pos.mpr z) (show 0<p+x by omega)]

private def tailD (b : Bool) (k : ℤ) (n : ℕ) : ℤ :=
  if (n+1)%(len b)=0 then 2*start b k else if b then 2 else 1
private lemma formDigit (b : Bool) (k : ℤ) (n : ℕ) : digit b k (idx b n)=tailD b k n := by
  unfold digit tailD; congr 1; cases b <;> simp [idx,len,Fin.ofNat] <;> omega
private lemma periods (b : Bool) {k : ℤ} (hk : 1 ≤ k) (h : ℕ) :
    (∀ n : ℕ,tailD b k (n+h)=tailD b k n) ↔ len b∣h := by
  cases b <;> constructor
  · intro p; change 5∣h
    have E := p 4; dsimp [tailD,start,len] at E; split_ifs at E with H <;> omega
  · rintro ⟨j,rfl⟩ n; simp [tailD,len,Nat.add_comm,Nat.add_left_comm,Nat.add_mod]
  · intro p; change 3∣h
    have E := p 2; dsimp [tailD,start,len] at E; split_ifs at E with H <;> omega
  · rintro ⟨j,rfl⟩ n; simp [tailD,len,Nat.add_comm,Nat.add_left_comm,Nat.add_mod]

end EulerPeriods

open EulerPeriods in
/-- **Euler’s period-three and period-five Pell families.**
For a positive integer k choose the same sign twice and put d=(3k±1)²+(4k±1)². With the plus
sign the continued fraction of √d starts at 5k+1 and repeats 2, 2, 10k+2. With the minus sign
it starts at 5k−2 and repeats 1, 1, 1, 1, 10k−4. The least tail periods are three and five.
For the negative Pell equation x²−dy²=−1, the least solution with both coordinates positive
is (25k±7,5), with the same sign.

Source: Franz Lemmermeyer, *Higher Descent on Pell Conics II*, [§1.2, p. 4](https://arxiv.org/pdf/math/0311296#page=4).
The periods are Euler’s two families as computed in the paper; the minimal solutions follow here. -/
public theorem eulers_period_three_and_period_five_pell_families (k : ℤ) (hk : 1 ≤ k)
    (plus : Bool) :
    let s : ℤ := if plus then 1 else -1
    let d : ℤ := (3*k+s)^2+(4*k+s)^2
    let r := Real.sqrt (d:ℝ)
    let a := if plus then 5*k+1 else 5*k-2
    let L : ℕ := if plus then 3 else 5
    let digit (n : ℕ) : ℤ := if (n+1)%L=0 then 2*a else if plus then 2 else 1
    let p := 25*k+7*s
    ⌊r⌋=a ∧ (∀ n,(GenContFract.of r).s.get? n=some ⟨1,(digit n:ℝ)⟩) ∧
    (∀ h,(∀ n : ℕ,(GenContFract.of r).s.get? (n+h)=(GenContFract.of r).s.get? n) ↔ L∣h) ∧
    p^2-d*5^2= -1 ∧ ∀ x y : ℤ, 0<x → 0<y → x^2-d*y^2= -1 → 5≤y ∧ p≤x := by
  have g := allDigits plus hk
  have digits (n : ℕ) : (GenContFract.of (Real.sqrt (rad plus k))).s.get? n=
      some ⟨1,(tailD plus k n:ℝ)⟩ := (g.2 n).trans (by rw [formDigit])
  have per (h : ℕ) : (∀ n : ℕ,(GenContFract.of (Real.sqrt (rad plus k))).s.get? (n+h)=
      (GenContFract.of (Real.sqrt (rad plus k))).s.get? n) ↔ len plus∣h := by
    rw [←periods plus hk]
    simp only [digits,Option.some.injEq,GenContFract.Pair.mk.injEq,true_and,Int.cast_inj]
  refine ⟨g.1,digits,per,?_⟩; cases plus
  · simpa [rad,sub_eq_add_neg] using pellMin false hk
  · simpa [rad] using pellMin true hk

end MetaMathlibExt
