/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Weight-preserving interval errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance on aligned words. The
interval-flip model and its exact neutral-report count are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.WeightNeutralIntervalErrors
open Finset

/-- **Signed prefix height of a bit word.** Every one contributes one and every zero
contributes minus one. The height is taken just before the indicated endpoint.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133. Vadhan defines distance by mismatches of aligned coordinates.
Signed prefix heights refer to the interval-complement model studied here. -/
def height (x : ℕ → Bool) (j : ℕ) : ℤ := ∑ i ∈ range j,if x i then 1 else -1

/-- **Report after complementing a half-open interval.** All bits at positions
from the left endpoint up to but excluding the right endpoint are flipped. Positions
outside that interval are unchanged, including those beyond the stated word length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133. The source models aligned words. The common interval error
considered here is a separate noise restriction. -/
def flip (x : ℕ → Bool) (i j t : ℕ) := if i ≤ t ∧ t < j then !x t else x t

/-- **Number of distinct nonempty interval flips preserving weight.** Among the
first $n$ positions of a binary word, an interval flip preserves its number of ones
exactly when its endpoints have equal signed prefix heights. Let $m_h$ count endpoints
of height $h$, including both endpoints zero and $n$. Twice the number of distinct
changed reports with unchanged weight is the sum of $m_h(m_h-1)$ over attained heights.
There is no contribution from empty intervals or from the unchanged word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133. Vadhan defines Hamming distance between aligned words. The
criterion and enumeration for this interval error are proved here. -/
theorem neutral (x : ℕ → Bool) (n : ℕ) :
    let pts := range (n+1); let h := height x; let m := fun z ↦ #(pts.filter (fun i ↦ h i=z))
    let P := (pts ×ˢ pts).filter (fun p ↦ p.1<p.2 ∧ h p.1=h p.2)
    let reports := open scoped Classical in P.image (fun p ↦ flip x p.1 p.2)
    (∀ i j,i < j → j≤n → ((∑ t ∈ range n,(flip x i j t).toNat)=
      ∑ t ∈ range n,(x t).toNat ↔ h i=h j)) ∧
      2*reports.card=∑ z ∈ pts.image h,m z*(m z-1) := by
  classical
  intro pts h m P reports
  have count i j (lt : i < j) (le : j≤n) :
      (∑ t ∈ range n,((flip x i j t).toNat:ℤ))-(∑ t ∈ range n,((x t).toNat:ℤ))=h i-h j := by
    have row t : ((flip x i j t).toNat:ℤ)-(x t).toNat=
        (if t < i then (if x t then 1 else -1) else 0)-
          (if t < j then (if x t then 1 else -1) else 0) := by
      by_cases a : t < i
      · have b : t < j := by omega
        simp [flip,a,b,show ¬i≤t by omega]
      · by_cases b : t < j <;> cases e : x t <;> simp [flip,a,b,e,show i≤t by omega]
    rw [← sum_sub_distrib]; simp_rw [row,sum_sub_distrib,← sum_filter]
    have filt k (hk : k≤n) : (range n).filter (·<k)=range k := by ext; simp; omega
    rw [filt i (by omega),filt j le]; rfl
  have inj : Set.InjOn (fun p : ℕ × ℕ ↦ flip x p.1 p.2) ↑P := by
    rintro ⟨a,b⟩ hp ⟨c,d⟩ hq eq
    have ab := (mem_filter.mp hp).2.1; have cd := (mem_filter.mp hq).2.1
    have same t : (a≤t ∧ t<b) ↔ (c≤t ∧ t<d) := by
      have v := congrFun eq t
      change (if a≤t ∧ t < b then !x t else x t)=(if c≤t ∧ t < d then !x t else x t) at v
      by_cases x₁ : a≤t ∧ t < b <;> by_cases x₂ : c≤t ∧ t < d <;> simp_all; omega
    have u := same a; have v := same c; have y := same b; have z := same d
    dsimp at ab cd; congr 1 <;> omega
  have pairs : P.card=∑ i ∈ pts, #((pts.filter fun j ↦ h j=h i).filter (fun j ↦ i < j)) := by
    dsimp [P]; rw [card_filter,Finset.sum_product]; apply sum_congr rfl; intro i _
    rw [card_filter, sum_filter]; apply sum_congr rfl; intro j _; split_ifs <;> simp_all
  let C := fun z ↦ pts.filter (fun i ↦ h i=z)
  have fibre z : 2*(∑ i ∈ C z,#((C z).filter fun j ↦ i < j))=m z*(m z-1) := by
    let A := C z
    have eq : (∑ i ∈ A,#(A.filter fun j ↦ i < j))=(∑ i ∈ A,#(A.filter fun j ↦ j < i)) := by
      simp_rw [card_filter]; rw [sum_comm]
    have sum i (hi : i ∈ A) : #(A.filter fun j ↦ i < j)+#(A.filter fun j ↦ j < i)=A.card-1 := by
      rw [← card_union_of_disjoint (by
        apply disjoint_left.mpr; intro j a b
        have ha := (mem_filter.mp a).2; have hb := (mem_filter.mp b).2; omega)]
      have sets : (A.filter fun j ↦ i < j) ∪ (A.filter fun j ↦ j < i)=A.erase i := by
        ext j; simp only [mem_union,mem_filter,mem_erase]; constructor
        · rintro (⟨z,e⟩|⟨z,e⟩)
          · exact ⟨e.ne',z⟩
          · exact ⟨e.ne,z⟩
        · rintro ⟨ne,z⟩; rcases lt_or_gt_of_ne ne with e|e
          · exact Or.inr ⟨z,e⟩
          · exact Or.inl ⟨z,e⟩
      rw [sets,card_erase_of_mem hi]
    change 2*(∑ i ∈ A,_) = A.card*(A.card-1); rw [two_mul]; conv_lhs => rhs; rw [eq]
    rw [← sum_add_distrib,sum_congr rfl sum,sum_const,nsmul_eq_mul,Nat.cast_id]
  refine ⟨?_,?_⟩
  · intro i j lt le; have e := count i j lt le
    constructor <;> intro eq
    · have z := congrArg (Nat.cast : ℕ → ℤ) eq; push_cast at z; omega
    · apply Nat.cast_injective (R := ℤ); push_cast; omega
  · change 2*(P.image _).card=_; rw [card_image_of_injOn inj,pairs]
    rw [← sum_fiberwise_of_maps_to (g := h) (t := pts.image h) (fun i hi ↦ mem_image_of_mem _ hi)]
    rw [mul_sum]; apply sum_congr rfl; intro z _; rw [← fibre]; congr 1
    apply sum_congr rfl; intro i hi; rw [(mem_filter.mp hi).2]

end MathlibExt.InformationTheory.WeightNeutralIntervalErrors
