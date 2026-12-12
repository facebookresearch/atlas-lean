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
# Categorical plurality and collision concentration

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition and voting, pp. 22–23; §4.1.1, Definition 4.7, p. 85. Vadhan discusses repeated
binary votes and defines pair collision probability. The categorical three-draw rule and its
concentration characterization are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CategoricalThreeDrawPlurality
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Three-draw ballot.** Return the repeated label if there is one. If all three
draws differ, keep the first label rather than introducing another random tie break.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition and voting, pp. 22–23; §4.1.1, Definition 4.7, p. 85. Vadhan uses repeated
votes to reduce binary error. The present rule permits any finite label alphabet. -/
def ballot (a b c : I) := if b=c then b else a

/-- **Plurality concentrates a categorical law.** For three independent draws from
one finite probability vector, the probability of electing label $i$ is its mass times
one plus its excess over the pair collision probability. Every upper set in input-mass
order gains or maintains total mass. Pair collision probability cannot decrease, and
it stays unchanged exactly for laws constant on their positive support.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition and voting, pp. 22–23; §4.1.1, Definition 4.7, p. 85. Vadhan discusses binary
majority and defines the pair collision statistic. The categorical distribution and its equality
criterion are proved here. -/
theorem concentration (p : I → ℝ) (nn : ∀ i, 0 ≤ p i) (total : (∑ i, p i) = 1) :
    let cp := ∑ i,(p i)^2
    let q := fun i ↦ ∑ a,p a*(∑ b,p b*(∑ c,p c*(if ballot a b c=i then 1 else 0)))
    (∀ i,q i=p i*(1+p i-cp)) ∧ (∀ S : Finset I,(∀ i ∈ S,∀ j ∉ S,p j≤p i) →
      (∑ i ∈ S,p i)≤∑ i ∈ S,q i) ∧ cp≤∑ i,(q i)^2 ∧
      ((∑ i,(q i)^2)=cp ↔ ∀ i j,0<p i → 0<p j → p i=p j) := by
  intro cp q
  have form i : q i=p i*(1+p i-cp) := by
    let e := fun a : I ↦ if a=i then (1:ℝ) else 0
    have single a b c : (if ballot a b c=i then (1:ℝ) else 0)=e a+(if c=b then e b-e a else 0) := by
      by_cases bc : b=c <;> simp_all [ballot,e,eq_comm]
    have inner a b : (∑ c,p c*(if ballot a b c=i then (1:ℝ) else 0))=e a+p b*(e b-e a) := by
      simp_rw [single,mul_add,sum_add_distrib,← sum_mul,mul_ite,mul_zero]; simp [total]
    have pair a : (∑ b,p b*(e a+p b*(e b-e a)))=e a+(p i)^2-cp*e a := by
      have cell b : p b*(e a+p b*(e b-e a))=p b*e a+((p b)^2*e b-(p b)^2*e a) := by ring
      simp_rw [cell,sum_add_distrib,sum_sub_distrib,← sum_mul,total,one_mul]
      simp [e,mul_ite,cp]; ring
    dsimp only [q]; simp_rw [inner,pair,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    have last a : p a*(cp*e a)=cp*(p a*e a) := by ring
    simp_rw [last,← mul_sum,← sum_mul]; simp [e,mul_ite,total]; ring
  have gain i : q i-p i=p i*(p i-cp) := by rw [form]; ring
  have upper (S : Finset I) (ord : ∀ i ∈ S,∀ j ∉ S,p j≤p i) : (∑ i ∈ S,p i)≤∑ i ∈ S,q i := by
    let T := univ \ S; let m := ∑ i ∈ S,p i; let c := ∑ i ∈ S,(p i)^2
    have rest : (∑ j ∈ T,p j)+m=1 := by dsimp [T,m]; rw [sum_sdiff (subset_univ S)]; linarith
    have tail : (∑ j ∈ T,(p j)^2)+c=cp := by dsimp [T,c,cp]; rw [sum_sdiff (subset_univ S)]
    have cross : 0≤(∑ i ∈ S,∑ j ∈ T,p i*p j*(p i-p j)) := by
      exact sum_nonneg fun i hi ↦ sum_nonneg fun j hj ↦ mul_nonneg (mul_nonneg (nn i) (nn j))
        (sub_nonneg.mpr (ord i hi j (mem_sdiff.mp hj).2))
    have cell i j : p i*p j*(p i-p j)=(p i)^2*p j-p i*(p j)^2 := by ring
    simp_rw [cell,sum_sub_distrib,← mul_sum,← sum_mul] at cross
    change 0≤c*(∑ j ∈ T,p j)-m*(∑ j ∈ T,(p j)^2) at cross
    apply sub_nonneg.mp; rw [← sum_sub_distrib]
    simp_rw [gain,mul_sub,← sq,sum_sub_distrib,← sum_mul]
    change 0≤c-m*cp; nlinarith [congrArg (c * ·) rest,congrArg (m * ·) tail]
  have delta i : (q i)^2-(p i)^2=(q i-p i)^2+2*p i*(p i-cp)^2+2*cp*((p i)^2-cp*p i) := by
    rw [form]; ring
  have elim : (∑ i,((p i)^2-cp*p i))=0 := by rw [sum_sub_distrib,← mul_sum,total]; dsimp [cp]; ring
  have dif : (∑ i,(q i)^2)-cp=∑ i,((q i-p i)^2+2*p i*(p i-cp)^2) := by
    change (∑ i,(q i)^2)-(∑ i,(p i)^2)=_; rw [← sum_sub_distrib]
    simp_rw [delta,sum_add_distrib,← mul_sum,elim]; ring
  have ge i : 0≤(q i-p i)^2+2*p i*(p i-cp)^2 := by positivity [nn i]
  refine ⟨form,upper,by linarith [sum_nonneg (s := univ) (fun i _ ↦ ge i)],?_⟩
  constructor
  · intro eq; rw [eq,sub_self] at dif
    have val i (pos : 0<p i) : p i=cp := by
      have v := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ ge i)).mp dif.symm i (mem_univ _)
      have z : (q i-p i)^2=0 := by
        nlinarith [mul_nonneg (nn i) (sq_nonneg (p i-cp)),sq_nonneg (q i-p i)]
      have zero := sq_eq_zero_iff.mp z; rw [gain] at zero
      exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left pos.ne')
    exact fun i j hi hj ↦ (val i hi).trans (val j hj).symm
  · intro flat; apply sum_congr rfl; intro i _; by_cases z : p i=0; · simp [form,z]
    have row j : (p j)^2=p i*p j := by
      by_cases h : p j=0; · simp [h]
      rw [flat i j (lt_of_le_of_ne (nn i) (Ne.symm z)) (lt_of_le_of_ne (nn j) (Ne.symm h))]; ring
    have same : cp=p i := by dsimp only [cp]; simp_rw [row,← mul_sum,total,mul_one]
    rw [form,same]; ring

end MathlibExt.Probability.CategoricalThreeDrawPlurality
