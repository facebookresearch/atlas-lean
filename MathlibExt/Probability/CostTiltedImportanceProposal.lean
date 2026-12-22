/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Importance sampling with a binding site-price budget

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle sampling, p. 24; §2.3.3, tagged component sampling, pp. 29–30. Vadhan
considers oracle averages and samples through tagged components. The expected-price constraint,
optimal tilt and variance gap are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CostTiltedImportanceProposal
open Finset Set
variable {I : Type*} [Fintype I]

/-- **Second moment of a positive importance total.** A site drawn from the positive
probability table $p$ reports its contribution divided by that probability. Subtracting the
square of the same total converts each second moment into the estimator variance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle sampling, p. 24; §2.3.3, tagged component sampling, pp. 29–30. Vadhan
estimates finite oracle averages. This importance objective is defined here. -/
noncomputable def moment (a p : I → ℝ) := ∑ i,a i^2/p i

/-- **A price cap selects a unique optimal proposal.** Assume positive contributions,
nonnegative site prices, at least one zero-price site, and a positive cap strictly below the
mean price of the proposal proportional to the contributions. Divide the contributions by
square roots of one plus a common nonnegative multiplier times the price, then normalize.
Some such proposal spends the cap exactly. Among positive normalized proposals it uniquely
minimizes the second moment subject to that cap. The displayed excess is the sum of a
squared discrepancy and a nonnegative price for unused budget.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle sampling, p. 24; §2.3.3, tagged component sampling, pp. 29–30. Vadhan
discusses numerical oracle averages and sampling tagged components. The price-constrained
importance proposal and its excess-risk identity are proved here. -/
theorem design (a c : I → ℝ) (pa : ∀ i, 0 < a i) (nc : ∀ i, 0 ≤ c i) (o : I) (free : c o = 0)
    (b : ℝ) (pb : 0 < b) (bind : b * (∑ i, a i) < ∑ i, c i * a i) :
    let price := fun p : I → ℝ ↦ ∑ i,c i*p i
    let ok := fun p : I → ℝ ↦ (∀ i,0 < p i) ∧ (∑ i,p i)=1 ∧ price p ≤ b
    ∃ l : ℝ,0 ≤ l ∧ let w := fun i ↦ a i/Real.sqrt (1+l*c i); let Z := ∑ i,w i
      let q := fun i ↦ w i/Z
      ok q ∧ price q=b ∧ ∀ p,ok p →
        moment a p-moment a q=(∑ i,(a i*(p i-q i))^2/((q i)^2*p i))+Z^2*l*(b-price p) ∧
        moment a q ≤ moment a p ∧ (moment a p=moment a q ↔ p=q) := by
  classical
  intro price ok
  let u := fun (t : ℝ) i ↦ if c i=0 then a i else a i*Real.sqrt t/Real.sqrt (t+(1-t)*c i)
  let f := fun t ↦ ∑ i,(c i-b)*u t i
  have cont : ContinuousOn f (Icc 0 1) := by
    apply continuousOn_finsetSum; intro i _; dsimp only [u]; split_ifs with eq
    · exact continuousOn_const
    · have cp := lt_of_le_of_ne (nc i) (Ne.symm eq)
      apply continuousOn_const.mul; apply ContinuousOn.div
      · exact continuousOn_const.mul continuousOn_id.sqrt
      · fun_prop
      · intro t ht; apply (Real.sqrt_pos.mpr _).ne'; by_cases z : t=0
        · simpa [z] using cp
        · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne ht.1 (Ne.symm z))
            (mul_nonneg (sub_nonneg.mpr ht.2) cp.le)
  have low : f 0 < 0 := by
    have each i : (c i-b)*u 0 i ≤ 0 := by
      dsimp [u]; by_cases e : c i=0 <;> simp [e]; linarith only [mul_pos pb (pa i)]
    have neg : (c o-b)*u 0 o < 0 := by simp [u,free,pb,pa]
    exact sum_neg' (fun i _ ↦ each i) ⟨o,mem_univ _,neg⟩
  have high : 0 < f 1 := by
    dsimp [f,u]; simp only [Real.sqrt_one,mul_one,sub_self,zero_mul,add_zero,div_one,
      ite_self,sub_mul,sum_sub_distrib,← mul_sum]; linarith only [bind]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) cont
    (show (0:ℝ)∈Icc (f 0) (f 1) from ⟨low.le,high.le⟩)
  have pt : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith only [eq,low])
  let l := (1-t)/t; have nl : 0 ≤ l := div_nonneg (sub_nonneg.mpr ht.2) pt.le
  refine ⟨l,nl,?_⟩; intro w Z q
  have den i : 0 < 1+l*c i := by linarith only [mul_nonneg nl (nc i)]
  have wp i : 0 < w i := div_pos (pa i) (Real.sqrt_pos.mpr (den i))
  have zp : 0 < Z := sum_pos' (fun i _ ↦ (wp i).le) ⟨o,mem_univ _,wp o⟩
  have qp i : 0 < q i := div_pos (wp i) zp
  have same i : u t i=w i := by
    dsimp [u,w]; split_ifs with e; · simp [e]
    have id : t+(1-t)*c i=t*(1+l*c i) := by dsimp [l]; field_simp [pt.ne']
    rw [id,Real.sqrt_mul pt.le]
    field_simp [(Real.sqrt_pos.mpr pt).ne',(Real.sqrt_pos.mpr (den i)).ne']
  have norm : (∑ i,q i)=1 := by dsimp [q]; rw [← sum_div,div_self zp.ne']
  have priceQ : price q=b := by
    change (∑ i,(c i-b)*u t i)=0 at eq; simp_rw [same,sub_mul,sum_sub_distrib,← mul_sum] at eq
    dsimp [price,q]; simp_rw [← mul_div_assoc,← sum_div]; apply (div_eq_iff zp.ne').mpr
    linarith only [eq]
  refine ⟨⟨qp,norm,priceQ.le⟩,priceQ,?_⟩; intro p hp
  have coeff i : (a i)^2/(q i)^2=Z^2*(1+l*c i) := by
    dsimp [q,w]; field_simp [(pa i).ne',zp.ne',(Real.sqrt_pos.mpr (den i)).ne']
    rw [Real.sq_sqrt (den i).le]
  have per i : a i^2/p i-a i^2/q i=
      (a i*(p i-q i))^2/((q i)^2*p i)+Z^2*((q i-p i)+l*(c i*q i-c i*p i)) := by
    have e := (div_eq_iff (pow_ne_zero 2 (qp i).ne')).mp (coeff i)
    have algebra (a p q z l c : ℝ) (pn : p≠0) (qn : q≠0) (e : a^2=z^2*(1+l*c)*q^2) :
        a^2/p-a^2/q=(a*(p-q))^2/(q^2*p)+z^2*((q-p)+l*(c*q-c*p)) := by
      rw [mul_pow,e]; field_simp [pn,qn]; ring
    exact algebra _ _ _ _ _ _ (hp.1 i).ne' (qp i).ne' e
  have id : moment a p-moment a q=(∑ i,(a i*(p i-q i))^2/((q i)^2*p i))+Z^2*l*(b-price p) := by
    dsimp [moment]; rw [← sum_sub_distrib]
    simp only [per,sum_add_distrib,← mul_sum,sum_sub_distrib,norm,hp.2.1,sub_self,zero_add]
    dsimp [price] at priceQ ⊢; rw [priceQ]; ring
  have nn i : 0 ≤ (a i*(p i-q i))^2/((q i)^2*p i) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hp.1 i).le)
  have extra := mul_nonneg (mul_nonneg (sq_nonneg Z) nl) (sub_nonneg.mpr hp.2.2)
  have non := sum_nonneg (s := univ) (fun i _ ↦ nn i)
  refine ⟨id,by linarith only [id,extra,non],?_⟩; constructor
  · intro hit
    have z : (∑ i,(a i*(p i-q i))^2/((q i)^2*p i))=0 := by linarith only [id,extra,non,hit]
    funext i; have e := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ nn i)).mp z i (mem_univ _)
    by_contra ne; exact (div_pos (sq_pos_of_ne_zero (mul_ne_zero (pa i).ne' (sub_ne_zero.mpr ne)))
      (mul_pos (sq_pos_of_pos (qp i)) (hp.1 i))).ne' e
  · rintro rfl; rfl

end MathlibExt.Probability.CostTiltedImportanceProposal
