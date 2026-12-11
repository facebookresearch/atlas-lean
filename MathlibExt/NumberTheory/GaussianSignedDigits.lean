/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Gaussian signed digits in base one plus i

Project a Gaussian integer onto the two perpendicular directions given by a power of
$1+i$ and its quarter turn. One of the four signed directions reduces the norm below
the next place threshold. Smaller places can then be filled inductively.

## References

* Keith Conrad, *Ostrowski's theorem for Q(i)*, Lemma 6, p. 3,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskiQ(i).pdf>.
-/

namespace MathlibExt.NumberTheory

open Finset

private abbrev G := GaussianInt
private abbrev J : G := ⟨0,1⟩
private abbrev base : G := 1+J
private abbrev digit (x : G) := x=0 ∨ x=1 ∨ x= -1 ∨ x=J ∨ x= -J
private lemma weight (k : ℕ) : (base^k).norm=(2:ℤ)^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,Zsqrtd.norm_mul,ih,pow_succ]; rfl

private lemma closest (z w : G) (h : 0 < z.norm) (lt : z.norm < 2 * w.norm) :
    ∃ e : G, digit e ∧ e ≠ 0 ∧ (z-e*w).norm<w.norm := by
  let a := z.re*w.re+z.im*w.im; let b := z.im*w.re-z.re*w.im
  have ident : a^2+b^2=z.norm*w.norm := by dsimp [a,b,Zsqrtd.norm_def]; ring
  have sharp : z.norm < 2*a ∨ z.norm < -(2*a) ∨ z.norm < 2*b ∨ z.norm < -(2*b) := by
    by_contra! H
    obtain ⟨a1,a2,b1,b2⟩ := H
    have qa := mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr a2)
    have qb := mul_nonneg (sub_nonneg.mpr b1) (sub_nonneg.mpr b2)
    nlinarith only [ident,qa,qb,mul_pos h (sub_pos.mpr lt)]
  rcases sharp with ha|ha|hb|hb
  · refine ⟨1,Or.inr (Or.inl rfl),one_ne_zero,?_⟩; dsimp [a,Zsqrtd.norm_def] at ha
    simp [Zsqrtd.norm_def]; nlinarith only [ha]
  · refine ⟨-1,Or.inr (Or.inr (Or.inl rfl)),neg_ne_zero.mpr one_ne_zero,?_⟩
    dsimp [a,Zsqrtd.norm_def] at ha; simp [Zsqrtd.norm_def]; nlinarith only [ha]
  · refine ⟨J,Or.inr (Or.inr (Or.inr (Or.inl rfl))),by decide,?_⟩
    dsimp [b,Zsqrtd.norm_def] at hb; simp [J,Zsqrtd.norm_def,Zsqrtd.re_mul,Zsqrtd.im_mul]
    nlinarith only [hb]
  · refine ⟨-J,Or.inr (Or.inr (Or.inr (Or.inr rfl))),by decide,?_⟩
    dsimp [b,Zsqrtd.norm_def] at hb; simp [J,Zsqrtd.norm_def,Zsqrtd.re_mul,Zsqrtd.im_mul]
    nlinarith only [hb]

private lemma expandBelow (k : ℕ) (z : G) (hz : z.norm < 2 ^ k) :
    ∃ c : ℕ → G, (∀ j, digit (c j)) ∧ z = ∑ j ∈ range k, c j*base^j := by
  classical
  induction k generalizing z with
  | zero =>
    have := GaussianInt.norm_nonneg z; rw [pow_zero] at hz
    have H := GaussianInt.norm_eq_zero.mp (show z.norm = 0 by omega)
    exact ⟨fun _ ↦ 0,fun _ ↦ Or.inl rfl,by simpa using H⟩
  | succ k ih =>
    have choice : ∃ e : G, digit e ∧ (z-e*base^k).norm < 2^k := by
      by_cases lt : z.norm < 2^k
      · exact ⟨0,Or.inl rfl,by simpa using lt⟩
      · have pos : 0<z.norm := lt_of_lt_of_le (by positivity : 0<(2:ℤ)^k) (le_of_not_gt lt)
        obtain ⟨e,he,_,hl⟩ := closest z (base^k) pos (by
           rw [weight]; simpa [pow_succ,mul_comm] using hz)
        exact ⟨e,he,by rwa [weight] at hl⟩
    obtain ⟨e,he,hl⟩ := choice; obtain ⟨c,hc,eq⟩ := ih _ hl
    refine ⟨Function.update c k e,fun j ↦ by by_cases H : j=k <;> simp [Function.update,H,he,hc],?_⟩
    rw [sum_range_succ,Function.update_self]; have L : ∀ j ∈ range k, Function.update c k e j=c j :=
      fun j hj ↦ Function.update_of_ne (Nat.ne_of_lt (mem_range.mp hj)) ..
    simp only [sum_congr rfl (fun j hj ↦ congrArg (· * base^j) (L j hj)),← eq,sub_add_cancel]

/-- **Signed Gaussian digits in base one plus i with prescribed leading place.**
For every nonzero Gaussian integer $z$, let $k$ satisfy $2^k\le N(z)<2^{k+1}$.
There is an expansion of $z$ through position $k$ with digits $0,1,-1,i,-i$ and
nonzero digit at $k$. The expansion need not be unique.

Source: Keith Conrad, *Ostrowski's theorem for Q(i)*, Lemma 6 and proof, p. 3,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskiQ(i).pdf>. -/
public theorem gaussian_signed_digits (z : GaussianInt) (hz : z ≠ 0) :
    ∃ (k : ℕ) (c : ℕ → GaussianInt), (2 : ℤ) ^ k ≤ z.norm ∧ z.norm < 2 ^ (k + 1) ∧
      (∀ j, c j = 0 ∨ c j = 1 ∨ c j = -1 ∨ c j = ⟨0,1⟩ ∨ c j = -⟨0,1⟩) ∧ c k ≠ 0 ∧
      z = ∑ j ∈ Finset.range (k + 1), c j * (1 + (⟨0,1⟩ : GaussianInt)) ^ j := by
  classical
  let N := z.norm.toNat; let k := Nat.log 2 N
  have pos := GaussianInt.norm_pos.mpr hz
  have cast : (N:ℤ)=z.norm := Int.toNat_of_nonneg pos.le
  have h0 : N ≠ 0 := by omega
  have hk : (2:ℤ)^k ≤ z.norm := by rw [← cast]; exact_mod_cast Nat.pow_log_le_self 2 h0
  have hK : z.norm < 2^(k+1) := by
    rw [← cast]; exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) N
  obtain ⟨e,he,en,er⟩ := closest z (base^k) pos (by
           rw [weight]; simpa [pow_succ,mul_comm] using hK)
  rw [weight] at er; obtain ⟨c,hc,eq⟩ := expandBelow _ _ er
  refine ⟨k,Function.update c k e,hk,hK,fun j ↦ ?_,by simpa using en,?_⟩
  · change digit (Function.update c k e j)
    by_cases H : j=k <;> simp [Function.update,H,he,hc]
  · change z = ∑ j ∈ range (k+1), Function.update c k e j * base^j
    rw [sum_range_succ,Function.update_self]; have L : ∀ j ∈ range k, Function.update c k e j=c j :=
      fun j hj ↦ Function.update_of_ne (Nat.ne_of_lt (mem_range.mp hj)) ..
    simp only [sum_congr rfl (fun j hj ↦ congrArg (· * base^j) (L j hj)),← eq,sub_add_cancel]

end MathlibExt.NumberTheory
