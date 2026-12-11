/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sharp variation under bounded reweighting

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan gives the half-norm description of
statistical distance. The sharp finite-law reweighting envelope and its attaining distribution are
derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.BoundedTiltVariationEnvelope
open Finset
variable {I : Type*} [Fintype I]

/-- **Variation after tilting.** Multiply each atom of a finite law by its positive
likelihood weight and divide by the mean weight. Sum half the absolute changes of atom
mass. This compares the original law with its normalized tilt, not two unnormalized tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan gives the half-norm formula for statistical
distance. Here one law is obtained by reweighting the other. -/
noncomputable def variation (p w : I → ℝ) :=
  (∑ i, |p i*w i/(∑ j,p j*w j)-p i|)/2

/-- **Sharp likelihood-range bound.** Let every weight on a finite probability space lie
between $a^2$ and $b^2$ with $0<a<b$. Normalizing the tilt changes the law by at most
$(b-a)/(b+a)$ in total variation. Equality requires and suffices that the mean is $ab$
and all positive mass sits at the two weight endpoints. Thus squaring the parameters just
encodes the square roots of the lower and upper likelihood bounds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. The book defines statistical difference. This
two-endpoint inequality and the equality test are derived here. -/
theorem envelope (p w : I → ℝ) (a b : ℝ) (pa : 0 < a) (ab : a < b) (nn : ∀ i, 0 ≤ p i)
    (unit : ∑ i, p i = 1) (cap : ∀ i, a ^ 2 ≤ w i ∧ w i ≤ b ^ 2) :
    variation p w ≤ (b-a)/(b+a) ∧ (variation p w = (b-a)/(b+a) ↔
      (∑ i,p i*w i)=a*b ∧ ∀ i, 0 < p i → w i=a^2 ∨ w i=b^2) := by
  let m := ∑ i,p i*w i
  have low : a^2 ≤ m := by
    have z := sum_le_sum (s := univ) fun i _ ↦ mul_le_mul_of_nonneg_left (cap i).1 (nn i)
    rwa [← sum_mul,unit,one_mul] at z
  have high : m ≤ b^2 := by
    have z := sum_le_sum (s := univ) fun i _ ↦ mul_le_mul_of_nonneg_left (cap i).2 (nn i)
    rwa [← sum_mul,unit,one_mul] at z
  have mp : 0 < m := (sq_pos_of_pos pa).trans_le low
  have width : 0 < b^2-a^2 := by nlinarith [sq_nonneg (b-a)]
  have den : 0 < b+a := by linarith
  let gap := fun i ↦ if w i ≤ m then 2*(w i-a^2)*(b^2-m) else 2*(b^2-w i)*(m-a^2)
  have gn i : 0 ≤ gap i := by
    dsimp [gap]; split_ifs
    · exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (cap i).1)) (sub_nonneg.mpr high)
    · exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (cap i).2)) (sub_nonneg.mpr low)
  have localEq i : (b^2-a^2)*|w i-m|+gap i = (b^2-w i)*(m-a^2)+(w i-a^2)*(b^2-m) := by
    dsimp [gap]; split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
  have total : (b^2-a^2)*(∑ i,p i*|w i-m|)+(∑ i,p i*gap i) = 2*(b^2-m)*(m-a^2) := by
    have eq i : (b^2-a^2)*(p i*|w i-m|)+p i*gap i = (p i*b^2-p i*w i)*(m-a^2) +
        (p i*w i-p i*a^2)*(b^2-m) := by nlinarith only [congrArg (fun z : ℝ ↦ p i*z) (localEq i)]
    have z := sum_congr (s₁ := univ) rfl fun i _ ↦ eq i
    simp only [sum_add_distrib,← mul_sum,← sum_mul,sum_sub_distrib,unit,one_mul] at z
    change _ = (b^2-m)*(m-a^2)+(m-a^2)*(b^2-m) at z; linarith
  have tv : (∑ i,p i*|w i-m|)=2*m*variation p w := by
    have eq i : p i*w i/m-p i = p i/m*(w i-m) := by field_simp
    unfold variation; change _=2*m*((∑ i, |p i*w i/m-p i|)/2)
    simp_rw [eq,abs_mul,abs_of_nonneg (div_nonneg (nn _) mp.le),div_mul_eq_mul_div,← sum_div]
    field_simp
  rw [tv] at total
  have factor : (b^2-a^2)*((b-a)/(b+a))=(b-a)^2 := by field_simp; ring
  have ident : (2*m*(b^2-a^2))*((b-a)/(b+a)-variation p w) =
      2*(m-a*b)^2 + ∑ i,p i*gap i := by nlinarith only [total,congrArg (fun z : ℝ ↦ 2*m*z) factor]
  have all := sum_nonneg (s := univ) (fun i _ ↦ mul_nonneg (nn i) (gn i))
  have positive : 0 < 2*m*(b^2-a^2) := by positivity
  refine ⟨sub_nonneg.mp ((mul_nonneg_iff_of_pos_left positive).mp (ident ▸ by positivity)),?_⟩
  constructor
  · intro same; rw [same,sub_self,mul_zero] at ident
    have mm : m=a*b := by nlinarith only [ident,all,sq_nonneg (m-a*b)]
    refine ⟨mm,?_⟩; intro i hp
    have z := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (nn i) (gn i))).mp
      (show ∑ i,p i*gap i=0 by nlinarith only [ident,all,sq_nonneg (m-a*b)]) i (mem_univ _)
    have g := (mul_eq_zero.mp z).resolve_left hp.ne'; dsimp [gap] at g; split_ifs at g
    · left; have pos : 0 < b^2-m := by
        rw [mm]; nlinarith only [mul_pos (pa.trans ab) (sub_pos.mpr ab)]
      have e := (mul_eq_zero.mp g).resolve_right pos.ne'
      linarith only [e]
    · right; have pos : 0 < m-a^2 := by rw [mm]; nlinarith only [mul_pos pa (sub_pos.mpr ab)]
      have e := (mul_eq_zero.mp g).resolve_right pos.ne'
      linarith only [e]
  · rintro ⟨mm,h⟩; change m=a*b at mm
    have z : (∑ i,p i*gap i)=0 := by
      apply sum_eq_zero; intro i _; by_cases e : p i=0
      · simp [e]
      · rcases h i ((nn i).lt_of_ne (Ne.symm e)) with k|k
        · simp [gap,k,low]
        · have gt : m < b^2 := by
            rw [mm]; nlinarith only [mul_pos (pa.trans ab) (sub_pos.mpr ab)]
          simp [gap,k,not_le_of_gt gt]
    rw [z,show m-a*b=0 from sub_eq_zero.mpr mm] at ident
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero] at ident
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ident).resolve_left positive.ne')).symm

end MathlibExt.Probability.BoundedTiltVariationEnvelope
