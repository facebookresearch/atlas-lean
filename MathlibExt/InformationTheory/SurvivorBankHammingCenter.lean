/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Simultaneously robust bankwise midpoint choices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures the fraction of coordinate disagreements. This
allocation is over banks with prescribed disagreement counts and whole-bank erasures.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SurvivorBankHammingCenter
open Finset

/-- **Attainable signed Hamming imbalance in each bank.** If the two prototypes
have $d_i$ disagreements in bank $i$, assigning each disputed coordinate to one
of its two symbols gives an integer distance difference between $-d_i$ and $d_i$
with the same parity as $d_i$. Agreeing coordinates do not enter the comparison.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan normalizes the number of differing coordinates. The signed
difference in counts on each surviving bank is defined here. -/
def fits {I : Type*} (d : I → ℕ) (x : I → ℤ) :=
  ∀ i,|x i|≤(d i:ℤ) ∧ x i%2=(d i:ℤ)%2

private theorem upper {I : Type*} [Fintype I] (h g : I → ℤ)
    (small : ∀ i, -1 ≤ h i ∧ h i ≤ 1) (mag : ∀ i, |h i| ≤ |g i|)
    (total : (∑ i, h i) = ∑ i, g i) (s : Finset I) :
    ∃ t : Finset I,t.card=s.card ∧ (∑ i∈s,h i)≤∑ i∈t,g i := by
  classical
  let P := univ.filter (fun i ↦ 0<g i); let N := univ.filter (fun i ↦ 0≤g i)
  have cap : (∑ i∈s,h i)≤(s.card:ℤ) := by simpa using sum_le_sum (s:=s) (fun i _ ↦ (small i).2)
  by_cases few : s.card≤P.card
  · obtain ⟨t,sub,k⟩ := exists_subset_card_eq few; refine ⟨t,k,cap.trans ?_⟩; rw [←k]
    have lb i (hi : i∈t) : (1:ℤ)≤g i := (mem_filter.mp (sub hi)).2
    simpa using sum_le_sum lb
  have incl : P⊆N := fun i hi ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.le⟩
  by_cases mid : s.card≤N.card
  · obtain ⟨t,sub,big,k⟩ := exists_subsuperset_card_eq incl (by omega : P.card≤s.card) mid
    have mx (x : I → ℤ) : 2*(∑ i,max (x i) 0)=(∑ i,x i)+(∑ i,|x i|) := by
      rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _; cases le_total 0 (x i) with
      | inl z => rw [max_eq_left z,abs_of_nonneg z]; ring
      | inr z => rw [max_eq_right z,abs_of_nonpos z]; ring
    have m := sum_le_sum (s:=univ) (fun i _ ↦ mag i)
    have major : (∑ i,max (h i) 0)≤∑ i,max (g i) 0 := by linarith only [mx h,mx g,total,m]
    have pad : (∑ i∈s,h i)≤∑ i,max (h i) 0 := by
      apply (sum_le_sum (s:=s) fun i _ ↦ le_max_left (h i) 0).trans
      exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ ↦ le_max_right _ _)
    have gsum : (∑ i,max (g i) 0)=∑ i∈t,g i := by
      rw [←sum_filter_add_sum_filter_not univ (fun i ↦ i∈t)]
      simp only [filter_mem_eq_inter,univ_inter]
      have z : (∑ i∈univ.filter (fun i ↦ i∉t),max (g i) 0)=0 := by
        apply sum_eq_zero; intro i hi; apply max_eq_right; by_contra! pos
        exact (mem_filter.mp hi).2 (sub (mem_filter.mpr ⟨mem_univ _,pos⟩))
      rw [z,add_zero]; apply sum_congr rfl; intro i hi; exact max_eq_left (mem_filter.mp (big hi)).2
    exact ⟨t,k,pad.trans (gsum ▸ major)⟩
  · have cut : sᶜ.card≤Nᶜ.card := by rw [card_compl,card_compl]; omega
    obtain ⟨v,sub,k⟩ := exists_subset_card_eq cut; refine ⟨vᶜ,?_,?_⟩
    · rw [card_compl,k,card_compl]; have := card_le_univ s; omega
    · have bound i (hi : i∈v) : g i≤ -1 := by
        have n := mem_compl.mp (sub hi)
        simp only [N,mem_filter,mem_univ,true_and,not_le] at n
        omega
      have low := sum_le_sum bound; have high := sum_le_sum (s:=sᶜ) (fun i _ ↦ (small i).1)
      simp only [sum_const,nsmul_eq_mul,k] at low high
      have a := s.sum_add_sum_compl h
      have b := v.sum_add_sum_compl g
      linarith only [a,b,total,low,high]

/-- **One bankwise midpoint minimizes every survivor-quota imbalance at once.**
On finitely many banks choose signs of the odd banks so that the global distance
difference is zero or one, according to the parity of their count. The resulting
word balances every individual bank to within one. Against any other attainable
word of the same total difference, each subset of surviving banks has a subset
of the same size for the rival whose absolute difference is at least as large.
The midpoint is chosen before the number of surviving banks is known.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance by a fraction of sites.
The common choice optimal for all surviving bank counts is proved here. -/
theorem midpoint {I : Type*} [Fintype I] (d : I → ℕ) :
    ∃ h : I → ℤ,fits d h ∧ (∀ i,|h i|≤1) ∧ (∑ i,h i)=((univ.filter (fun i ↦ d i%2=1)).card%2:ℕ) ∧
      ∀ g,fits d g → (∑ i,h i)=(∑ i,g i) → ∀ s : Finset I,∃ t : Finset I,t.card=s.card ∧
        |∑ i∈s,h i|≤|∑ i∈t,g i| := by
  classical
  let O := univ.filter (fun i ↦ d i%2=1)
  obtain ⟨P,sub,k⟩ := exists_subset_card_eq (show O.card/2≤O.card by omega)
  let b := fun (s : Finset I) i ↦ if i∈s then (1:ℤ) else 0
  let h := fun i ↦ b O i-2*b P i
  have shape i : (i∈P → h i= -1) ∧ (i∈O → i∉P → h i=1) ∧ (i∉O → h i=0) := by
    refine ⟨fun p ↦ ?_,fun o p ↦ ?_,fun o ↦ ?_⟩
    · simp [h,b,p,sub p]
    · simp [h,b,o,p]
    · simp [h,b,o,mt (@sub i) o]
  have small i : |h i|≤1 := by by_cases p : i∈P <;> by_cases o : i∈O <;> simp_all
  have fit : fits d h := by
    intro i; have m := shape i; have o : i∈O ↔ d i%2=1 := by simp [O]
    by_cases p : i∈P
    · rw [m.1 p]; have := o.mp (sub p); norm_num; omega
    · by_cases z : i∈O
      · rw [m.2.1 z p]; have := o.mp z; norm_num; omega
      · rw [m.2.2 z]; have := mt o.mpr z; norm_num; omega
  have sumB s : (∑ i,b s i)=(s.card:ℤ) := by simp [b,sum_ite_mem]
  refine ⟨h,fit,small,?_,?_⟩
  · change (∑ i,(b O i-2*b P i))=((O.card%2:ℕ):ℤ); rw [sum_sub_distrib,←mul_sum,sumB,sumB,k]; omega
  · intro g legal eq s; have mag i : |h i|≤|g i| := by
      have a := small i; have z := (fit i).2.trans (legal i).2.symm
      rw [abs_le] at a; by_cases hg : 0≤g i <;> by_cases hh : 0≤h i
      all_goals first | rw [abs_of_nonneg hg] | rw [abs_of_neg (lt_of_not_ge hg)]
      all_goals first | rw [abs_of_nonneg hh] | rw [abs_of_neg (lt_of_not_ge hh)]
      all_goals omega
    by_cases pos : 0≤∑ i∈s,h i
    · obtain ⟨t,k,e⟩ := upper h g (fun i ↦ abs_le.mp (small i)) mag eq s
      exact ⟨t,k,(abs_of_nonneg pos ▸ e).trans (le_abs_self _)⟩
    · have neg i : |(-h i)| ≤ 1 := by simpa using small i
      obtain ⟨t,k,e⟩ := upper (fun i ↦ -h i) (fun i ↦ -g i) (fun i ↦ abs_le.mp (neg i))
        (fun i ↦ by simpa using mag i) (by simpa [sum_neg_distrib] using congrArg Neg.neg eq) s
      simp only [sum_neg_distrib] at e; refine ⟨t,k,?_⟩
      rw [abs_of_neg (lt_of_not_ge pos)]; exact e.trans (neg_le_abs _)

end MathlibExt.InformationTheory.SurvivorBankHammingCenter
