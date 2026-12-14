/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open Finset

namespace InformationTheory

private theorem panel_point (t k : ℝ) (pk : 0 < k) :
    k*(k*|t|-t^2) ≤ |t*(k^2-t^2)| := by
  rw [abs_mul,← sq_abs t]; rcases le_total |t| k with h | h
  · have p := sub_nonneg.mpr (sq_le_sq' (by linarith [abs_nonneg t]) h)
    rw [abs_of_nonneg p]
    nlinarith [mul_nonneg (sq_nonneg |t|) (sub_nonneg.mpr h)]
  · have p := mul_nonneg (abs_nonneg t) (sub_nonneg.mpr h)
    have q := mul_nonneg pk.le p
    nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg (k^2-|t|^2))]

/-- **An oriented reading can exclude the usual floor for six-vote parity.**
Each panel first draws a latent mean in $[-1,1]$, then independent signs with that mean. The
unconditional sign mean is $d$; the mean products of two and four signs are $a$ and $ak^2$,
with $a\le k^2$ and $0<k\le1$. For any finite mixing law the six-sign mean product exceeds
or equals $ak^4+k^2\max(0,k|d|-a)^2$. The uncorrected floor $ak^4$ is attainable precisely
for $k|d|\le a$. On that entire band a mixture of the three means $-k,0,k$ suffices.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.24, p. 179, gives independent Bernoulli reads at a common input.
Proved here: the orientation obstruction, quantitative excess and complete band of floor fits.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem oriented_panel_sixth_floor (a k d : ℝ) (pk : 0 < k)
    (ak : a ≤ k ^ 2) (ku : k ≤ 1) :
    (∀ {I : Type} [Fintype I] (w t : I → ℝ), (∀ i, 0≤w i ∧ |t i|≤1) →
      (∑ i,w i)=1 → (∑ i,w i*t i)=d → (∑ i,w i*(t i)^2)=a → (∑ i,w i*(t i)^4)=a*k^2 →
      a*k^4+k^2*(max 0 (k*|d|-a))^2 ≤ ∑ i,w i*(t i)^6) ∧
    ((∃ w t : Fin 3 → ℝ, (∀ i, 0≤w i ∧ |t i|≤1) ∧ (∑ i,w i)=1 ∧
      (∑ i,w i*t i)=d ∧ (∑ i,w i*(t i)^2)=a ∧ (∑ i,w i*(t i)^4)=a*k^2 ∧
      (∑ i,w i*(t i)^6)=a*k^4) ↔ k*|d|≤a) := by
  have bound {I : Type} [Fintype I] (w t : I → ℝ) (pp : ∀ i, 0≤w i ∧ |t i|≤1)
      (sw : (∑ i,w i)=1) (sd : (∑ i,w i*t i)=d) (s2 : (∑ i,w i*(t i)^2)=a)
      (s4 : (∑ i,w i*(t i)^4)=a*k^2) : a*k^4+k^2*(max 0 (k*|d|-a))^2 ≤ ∑ i,w i*(t i)^6 := by
    let y := fun i => |t i*(k^2-(t i)^2)|
    let b := ∑ i,w i*y i
    have pos : 0≤b := sum_nonneg fun i _ => mul_nonneg (pp i).1 (abs_nonneg _)
    have v : b^2 ≤ ∑ i,w i*(y i)^2 := by
      have pt (i : I) : w i*(y i-b)^2 = w i*(y i)^2-2*b*(w i*y i)+b^2*w i := by ring
      have nn := sum_nonneg (s:=univ) fun i _ => mul_nonneg (pp i).1 (sq_nonneg (y i-b))
      simp_rw [pt] at nn; rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sw] at nn
      change 0≤_ - 2*b*b+b^2*1 at nn; linarith
    have err : (∑ i,w i*(y i)^2)=(∑ i,w i*(t i)^6)-a*k^4 := by
      have pt (i : I) : w i*(y i)^2 = w i*(t i)^6-2*k^2*(w i*(t i)^4)+k^4*(w i*(t i)^2) := by
        dsimp [y]; rw [sq_abs]; ring
      simp_rw [pt]; rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,s2,s4]; ring
    have absd : |d|≤∑ i,w i*|t i| := by
      rw [← sd]; have e := abs_sum_le_sum_abs (fun i => w i*t i) univ
      simpa only [abs_mul,abs_of_nonneg (pp _).1] using e
    have small := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (panel_point (t i) k pk)
      (pp i).1
    have pt (i : I) : w i*(k*(k*|t i|-(t i)^2))=k^2*(w i*|t i|)-k*(w i*(t i)^2) := by ring
    simp_rw [pt] at small; rw [sum_sub_distrib,← mul_sum,← mul_sum,s2] at small
    have low : k*max 0 (k*|d|-a)≤b := by
      rcases le_total (k*|d|-a) 0 with h|h
      · simpa only [max_eq_left h,mul_zero] using pos
      · rw [max_eq_right h]; change _≤∑ i,w i*y i
        change k^2*(∑ i,w i*|t i|)-k*a≤∑ i,w i*y i at small
        nlinarith only [small,mul_le_mul_of_nonneg_left absd (sq_nonneg k)]
    rw [err] at v
    nlinarith only [v,mul_self_le_mul_self (mul_nonneg pk.le (le_max_left _ _)) low]
  refine ⟨@bound,?_⟩; constructor
  · rintro ⟨w,t,p,sw,sd,s2,s4,s6⟩
    have h := bound w t p sw sd s2 s4; rw [s6] at h
    by_contra! bad; rw [max_eq_right (sub_nonneg.mpr bad.le)] at h
    nlinarith only [h,mul_pos (sq_pos_of_pos pk) (sq_pos_of_pos (sub_pos.mpr bad))]
  · intro hd
    let w : Fin 3 → ℝ := ![(a-k*d)/(2*k^2),1-a/k^2,(a+k*d)/(2*k^2)]
    let t : Fin 3 → ℝ := ![-k,0,k]
    have lo : -a≤k*d := by nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le d) pk.le]
    have hi : k*d≤a := (mul_le_mul_of_nonneg_left (le_abs_self d) pk.le).trans hd
    refine ⟨w,t,?_,?_⟩
    · have m0 := div_nonneg (sub_nonneg.mpr hi) (by positivity : 0≤2*k^2)
      have m1 := (div_le_one (sq_pos_of_pos pk)).mpr ak
      have m2 := div_nonneg (show 0≤a+k*d by linarith) (by positivity : 0≤2*k^2)
      intro i; fin_cases i <;> simp [w,t,abs_of_pos pk, *]
    · simp [w,t,Fin.sum_univ_succ]; field_simp
      refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

end InformationTheory
