/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Attainable second moments of a partially read bounded oracle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite bounded oracle averages, p. 24; §3.5.4, variance calculations, pp. 68–69. Vadhan
estimates bounded oracle means and computes second moments. The sharp fixed-sum completion
interval for unread scores is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FixedSumUnseenScoreEnergy
open Finset

/-- **Squared sum of unread scores.** Add this unnormalized energy to the known
squared scores before dividing by the full sample size to obtain a raw second moment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite bounded oracle averages, p. 24; §3.5.4, variance calculations, pp. 68–69. Vadhan
studies finite bounded scores and their variance. This quantity is the unread part of the
second-moment numerator. -/
noncomputable def energy {n : ℕ} (v : Fin n → ℝ) := ∑ i,(v i)^2

/-- **Exactly attainable energy at a fixed unread total.** There are $n>0$
unread entries in the unit interval, with residual sum $k+r$, $0\le k<n$ integral
and $0\le r\le1$. Every energy from $(k+r)^2/n$ to $k+r^2$ is attained and none
outside is. The lower endpoint uses equal scores; the upper endpoint uses $k$ ones,
one entry $r$ and zeros elsewhere. Endpoints may coincide. Known readings simply add
a fixed constant to this interval, and the known mean fixes the variance correction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite bounded oracle averages, p. 24; §3.5.4, variance calculations, pp. 68–69. Vadhan
estimates averages and computes second moments. The exact completion interval with a supplied
score total is proved here. -/
theorem interval (n k : ℕ) (hk : k < n) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let T := (k:ℝ)+r; let top := fun i : Fin n ↦ if i.val<k then (1:ℝ) else if i.val=k then r else 0
    let fit := fun v : Fin n → ℝ ↦ (∀ i,v i ∈ Set.Icc (0:ℝ) 1) ∧ (∑ i,v i)=T
    fit top ∧ energy top=(k:ℝ)+r^2 ∧
      ∀ z : ℝ,(∃ v,fit v ∧ energy v=z) ↔ T^2/n≤z ∧ z≤(k:ℝ)+r^2 := by
  classical
  intro T top fit; let μ := T/n; let j : Fin n := ⟨k,hk⟩; let S := Iio j
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have size : S.card=k := by simp [S,j]
  have point i : top i=(if i ∈ S then (1:ℝ) else 0)+(if i=j then r else 0) := by
    by_cases l : i.val<k <;> by_cases e : i.val=k <;> simp_all [S,j,top,Fin.ext_iff,Fin.lt_def]
  have peak : fit top := by
    constructor; · intro i; dsimp [top]; split_ifs <;> simp_all [Set.mem_Icc]
    simp_rw [point,sum_add_distrib]; simp [size,T]
  have square i : (top i)^2=(if i ∈ S then (1:ℝ) else 0)+(if i=j then r^2 else 0) := by
    by_cases l : i.val<k <;> by_cases e : i.val=k <;> simp_all [top,S,j,Fin.lt_def,Fin.ext_iff]
  have maxVal : energy top=(k:ℝ)+r^2 := by
    dsimp [energy]; simp_rw [square,sum_add_distrib]; simp [size]
  have minBox : μ ∈ Set.Icc (0:ℝ) 1 := by
    dsimp [μ,T]; constructor
    · exact div_nonneg (by linarith [hr.1,(Nat.cast_nonneg k : (0:ℝ)≤k)]) np.le
    · apply (div_le_one np).mpr
      have le : (k:ℝ)+1≤n := by exact_mod_cast hk
      linarith [hr.2]
  have lower (v : Fin n → ℝ) (fitV : fit v) : T^2/n≤energy v := by
    have non := sum_nonneg (s := univ) (fun i _ ↦ sq_nonneg (v i-μ))
    have cell i : (v i-μ)^2=(v i)^2-2*μ*v i+μ^2 := by ring
    simp_rw [cell,sum_add_distrib,sum_sub_distrib,← mul_sum,fitV.2] at non
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at non
    dsimp only [μ] at non; dsimp only [energy]; apply (div_le_iff₀ np).mpr
    field_simp [np.ne'] at non; nlinarith only [non]
  have upper (v : Fin n → ℝ) (fitV : fit v) : energy v≤(k:ℝ)+r^2 := by
    let σ := Tuple.sortDesc v; let w := v ∘ σ; let u := w j
    have anti : Antitone w := Tuple.antitone_sortDesc v
    have wb i : w i ∈ Set.Icc (0:ℝ) 1 := fitV.1 (σ i)
    have total : (∑ i,w i)=T := (Equiv.sum_comp σ v).trans fitV.2
    let B := ∑ i ∈ S,w i
    have chord i : (w i)^2≤u*w i+(if i ∈ S then w i-u else 0) := by
      by_cases h : i ∈ S
      · rw [ite_eq_left h]; have rel : u≤w i := anti (mem_Iio.mp h).le
        nlinarith [mul_nonneg (sub_nonneg.mpr rel) (sub_nonneg.mpr (wb i).2)]
      · rw [ite_eq_right h]; have rel : w i≤u := anti (le_of_not_gt (by simpa [S] using h))
        nlinarith [mul_nonneg (wb i).1 (sub_nonneg.mpr rel)]
    have sum := sum_le_sum (s := univ) (fun i _ ↦ chord i)
    rw [sum_add_distrib,← mul_sum,total,← sum_filter] at sum
    simp only [filter_mem_eq_inter,univ_inter,sum_sub_distrib,sum_const,size,nsmul_eq_mul] at sum
    have ub : B≤(k:ℝ) := by
      calc B ≤ ∑ _i ∈ S,(1:ℝ) := sum_le_sum fun i _ ↦ (wb i).2
           _ = _ := by simp [size]
    have ub2 : B+u≤T := by
      rw [← total]; dsimp only [B,u]
      rw [add_comm,← sum_insert (f := w) (by simp [S] : j ∉ S)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ (wb i).1)
    have perm : (∑ i,(w i)^2)=energy v := Equiv.sum_comp σ (fun i ↦ (v i)^2)
    rw [perm] at sum; change energy v≤u*T+(B-k*u) at sum; dsimp [T] at sum ub2
    rcases le_total u r with le|le
    · nlinarith [mul_nonneg (sub_nonneg.mpr le) hr.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hr.2)]
  refine ⟨peak,maxVal,?_⟩; intro z; constructor
  · rintro ⟨v,h,rfl⟩; exact ⟨lower v h,upper v h⟩
  · rintro ⟨lo,hi⟩; let base := T^2/n; let gap := energy top-base
    by_cases equal : gap=0; · exact ⟨top,peak,by dsimp [gap,base] at equal; linarith⟩
    have gp : 0<gap := lt_of_le_of_ne (sub_nonneg.mpr (lower top peak)) (Ne.symm equal)
    let t := Real.sqrt ((z-base)/gap); have tn : 0≤t := Real.sqrt_nonneg _
    have tt : t^2=(z-base)/gap := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr lo) gp.le)
    have cap : t≤1 := by
      have h : (z-base)/gap≤1 := (div_le_one gp).mpr (by dsimp [gap]; linarith)
      nlinarith
    let v := fun i ↦ (1-t)*μ+t*top i
    have box i : v i ∈ Set.Icc (0:ℝ) 1 := by
      dsimp [v]; constructor <;> nlinarith [
        mul_nonneg (sub_nonneg.mpr cap) minBox.1,mul_nonneg tn (peak.1 i).1,
        mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr minBox.2),
        mul_nonneg tn (sub_nonneg.mpr (peak.1 i).2)]
    have center : (n:ℝ)*μ=T := by dsimp [μ]; field_simp [np.ne']
    have sumV : (∑ i,v i)=T := by
      dsimp [v]
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,peak.2]
      linear_combination (1-t)*center
    have cell i : (v i)^2=t^2*(top i)^2+2*t*(1-t)*μ*top i+((1-t)*μ)^2 := by dsimp [v]; ring
    refine ⟨v,⟨box,sumV⟩,?_⟩; dsimp only [energy]
    simp_rw [cell,sum_add_distrib,← mul_sum,peak.2,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    have e := (eq_div_iff gp.ne').mp tt; dsimp [gap,base,energy] at e; dsimp [μ]
    field_simp [np.ne'] at e ⊢; linear_combination e

end MathlibExt.Probability.FixedSumUnseenScoreEnergy
