/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

private def varBit (p : ℝ) := 4*p*(1-p)
private def third (p : ℝ) := p*|2 * (1-p)|^3+(1-p)*|2 * p|^3

private theorem third_formula {p : ℝ} (h : p ∈ Set.Icc (0 : ℝ) 1) :
    third p = 2*varBit p - varBit p^2 := by
  dsimp only [third,varBit]
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h.2)),
    abs_of_nonneg (mul_nonneg (by norm_num) h.1)]; ring

/-- **Attainable third absolute moments of a sign residual at fixed influence.**
A sign has success chance $p$ conditional on its fibre. Subtract its conditional mean.
If the average conditional variance is $v$, its third absolute moment can be any value
from $v$ to $2v-v^2$, inclusive, and no others. The upper endpoint requires constant
conditional variance on all positive-mass fibres; the lower endpoint requires each such
variance to be zero or one. Three fibres suffice for any feasible pair.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.10, p. 236, asks for moment bounds on a centered Boolean
coordinate residual. The sharp third-moment range at prescribed influence is proved here. -/
theorem influence_third_moment_range (v m : ℝ) :
    let fits := fun {I : Type} [Fintype I] (w p : I → ℝ) =>
      (∀ i, 0 ≤ w i) ∧ (∑ i,w i)=1 ∧ (∀ i,p i∈Set.Icc (0 : ℝ) 1) ∧
      (∑ i,w i*(4*p i*(1-p i)))=v ∧
      (∑ i,w i*(p i*|2*(1-p i)|^3+(1-p i)*|2*p i|^3))=m
    ((∃ w p : Fin 3 → ℝ, fits w p) ↔ v∈Set.Icc (0 : ℝ) 1 ∧ v≤m ∧ m≤2*v-v^2) ∧
    ∀ {I : Type} [Fintype I] (w p : I → ℝ), fits w p →
      (m=2*v-v^2 ↔ ∀ i,0<w i → 4*p i*(1-p i)=v) ∧
      (m=v ↔ ∀ i,0<w i → 4*p i*(1-p i)=0 ∨ 4*p i*(1-p i)=1) ∧
      v∈Set.Icc (0 : ℝ) 1 ∧ v≤m ∧ m≤2*v-v^2 := by
  classical
  intro fits
  have necessity {I : Type} [Fintype I] (w p : I → ℝ) (fit : fits w p) :
      (m=2*v-v^2 ↔ ∀ i,0<w i → varBit (p i)=v) ∧
      (m=v ↔ ∀ i,0<w i → varBit (p i)=0 ∨ varBit (p i)=1) ∧
      v∈Set.Icc (0 : ℝ) 1 ∧ v≤m ∧ m≤2*v-v^2 := by
    obtain ⟨nw,sw,hp,hv,hm⟩ := fit
    change (∑ i,w i*varBit (p i))=v at hv
    change (∑ i,w i*third (p i))=m at hm
    have good i : varBit (p i) ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [varBit]; exact ⟨by nlinarith only [mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2)],
        by nlinarith only [sq_nonneg (2*p i-1)]⟩
    have mv : v∈Set.Icc (0 : ℝ) 1 := by
      rw [←hv]; refine ⟨sum_nonneg (fun i _ => mul_nonneg (nw i) (good i).1),?_⟩
      exact (sum_le_sum (fun i _ => mul_le_of_le_one_right (nw i) (good i).2)).trans_eq sw
    have gap₁ : (∑ i,w i*(varBit (p i)-v)^2)=2*v-v^2-m := by
      have cell i : w i*(varBit (p i)-v)^2 = (2-2*v)*(w i*varBit (p i)) +
          v^2*w i-w i*third (p i) := by rw [third_formula (hp i)]; ring
      simp_rw [cell,sum_sub_distrib,sum_add_distrib,←mul_sum,hv,sw,hm]; ring
    have gap₂ : (∑ i,w i*(varBit (p i)*(1-varBit (p i))))=m-v := by
      have cell i : w i*(varBit (p i)*(1-varBit (p i)))=w i*third (p i)-w i*varBit (p i) := by
        rw [third_formula (hp i)]; ring
      simp_rw [cell,sum_sub_distrib,hv,hm]
    have nn₁ i := mul_nonneg (nw i) (sq_nonneg (varBit (p i)-v))
    have nn₂ i := mul_nonneg (nw i) (mul_nonneg (good i).1 (sub_nonneg.mpr (good i).2))
    have first : m=2*v-v^2 ↔ ∀ i,0<w i → varBit (p i)=v := by
      rw [eq_comm,←sub_eq_zero,←gap₁,sum_eq_zero_iff_of_nonneg (fun i _ => nn₁ i)]
      constructor
      · intro z i hi; exact sub_eq_zero.mp (pow_eq_zero_iff (by decide) |>.mp
          ((mul_eq_zero.mp (z i (mem_univ i))).resolve_left hi.ne'))
      · intro z i _; rcases (nw i).eq_or_lt with e|e
        · rw [←e,zero_mul]
        · rw [z i e,sub_self,zero_pow (by decide),mul_zero]
    have last : m=v ↔ ∀ i,0<w i → varBit (p i)=0 ∨ varBit (p i)=1 := by
      rw [←sub_eq_zero,←gap₂,sum_eq_zero_iff_of_nonneg (fun i _ => nn₂ i)]
      constructor
      · intro z i hi; rcases mul_eq_zero.mp ((mul_eq_zero.mp (z i (mem_univ i))).resolve_left
          hi.ne') with e|e
        · exact Or.inl e
        · exact Or.inr (sub_eq_zero.mp e).symm
      · intro z i _; rcases (nw i).eq_or_lt with e|e
        · rw [←e,zero_mul]
        · rcases z i e with h|h <;> simp [h]
    exact And.intro first ⟨last,mv,by linarith only [gap₂,sum_nonneg (s := univ) fun i _ => nn₂ i],
      by linarith only [gap₁,sum_nonneg (s := univ) fun i _ => nn₁ i]⟩
  refine ⟨⟨fun ⟨w,p,h⟩ => (necessity w p h).2.2,?_⟩,fun w p fit => necessity w p fit⟩
  rintro ⟨hv,lo,hi⟩
  let a := (1-sqrt (1-v))/2
  have va : varBit a=v := by dsimp only [a,varBit]; nlinarith only [sq_sqrt (sub_nonneg.mpr hv.2)]
  have ha : a∈Set.Icc (0 : ℝ) 1 := by
    have s := sqrt_nonneg (1-v); have us : sqrt (1-v)≤1 := (sqrt_le_one).mpr (by linarith [hv.1])
    dsimp only [a]; constructor <;> linarith
  have mix : ∃ t∈Set.Icc (0 : ℝ) 1, m=(1-t)*v+t*(2*v-v^2) := by
    by_cases e : v=2*v-v^2
    · exact ⟨0,by norm_num,by linarith⟩
    · have pos : 0<2*v-v^2-v := by linarith only [lt_of_le_of_ne (lo.trans hi) e]
      refine ⟨(m-v)/(2*v-v^2-v),⟨div_nonneg (sub_nonneg.mpr lo) pos.le,
        (div_le_one pos).mpr (by linarith)⟩,?_⟩
      have h := div_mul_cancel₀ (m-v) pos.ne'
      linarith only [h]
  obtain ⟨t,ht,eq⟩ := mix
  refine ⟨![(1-t)*(1-v),(1-t)*v,t],![(0 : ℝ),1/2,a],?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i
    · exact mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hv.2)
    · exact mul_nonneg (sub_nonneg.mpr ht.2) hv.1
    · exact ht.1
  · simp [Fin.sum_univ_succ]; ring
  · intro i; fin_cases i <;> first | exact ha | norm_num
  · change (∑ i : Fin 3, _ * varBit _)=_
    rw [Fin.sum_univ_three]; change _ * varBit 0+_ * varBit (1/2)+_ * varBit a=v
    rw [va]; norm_num [varBit]; ring
  · change (∑ i : Fin 3, _ * third _)=_
    rw [Fin.sum_univ_three]; change _ * third 0+_ * third (1/2)+_ * third a=m
    rw [third_formula ha,va]; norm_num [third]; linarith only [eq]

end MathlibExt.Probability
