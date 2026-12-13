/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Short-gap contributions to a paired root test

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, univariate polynomial tests, p. 14. Vadhan bounds the miss probability of
polynomial identity tests using roots. The cyclic correlated-key run/gap placement problem is
derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.StrideThreeRootGapPlacement
open Finset

/-- **Stride-three misses charged to gaps of exactly one nonroot.** Number the gaps
cyclically. A run with at least two consecutive roots at position $i$ contributes
one extra miss across each short gap touching it, indexed $i$ and $i+1$. The two
contributions are counted separately, even if there is only one run. Terms wholly
inside a root run or across gaps of other lengths are not included in this score.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, univariate polynomial tests, p. 14. Vadhan bounds the roots hit by univariate
identity tests. This score instead tracks paired tests at a fixed cyclic spacing. -/
def score (n : ℕ) (L S : Finset ℕ) :=
  (L ∩ S).card+((L.image (fun i ↦ (i+1)%n)) ∩ S).card

private theorem rotate {n : ℕ} (pn : 0 < n) (L : Finset ℕ) (sub : L ⊆ range n) :
    let R := L.image (fun i ↦ (i+1)%n); R.card=L.card ∧ R⊆range n := by
  intro R; constructor
  · apply card_image_of_injOn; intro i hi j hj e
    have x := mem_range.mp (sub hi); have y := mem_range.mp (sub hj)
    change (i+1)%n=(j+1)%n at e
    rcases lt_or_eq_of_le (show i+1≤n by omega) with a|a <;>
      rcases lt_or_eq_of_le (show j+1≤n by omega) with b|b <;>
      simp only [Nat.mod_eq_of_lt,a,b,Nat.mod_self] at e <;> omega
  · intro i hi; obtain ⟨j,_,rfl⟩ := mem_image.mp hi; exact mem_range.mpr (Nat.mod_lt _ pn)

private theorem full {n : ℕ} (L : Finset ℕ) (sub : L ⊆ range n) (ne : L.Nonempty)
    (closed : ∀ i ∈ L, (i + 1) % n ∈ L) : L = range n := by
  let m := L.max' ne; have hm := L.max'_mem ne; have cap := mem_range.mp (sub hm)
  have last : m+1=n := by
    by_contra h; have lt : m+1<n := by omega
    have hit := closed m hm; rw [Nat.mod_eq_of_lt lt] at hit; have z := le_max' L _ hit
    change m+1≤m at z; omega
  have zero := closed m hm; rw [last,Nat.mod_self] at zero
  apply Subset.antisymm sub; intro i hi; have inside := mem_range.mp hi
  induction i with
  | zero => exact zero
  | succ i ih =>
    have pre := ih (mem_range.mpr (by omega)) (by omega); have hit := closed i pre
    rwa [Nat.mod_eq_of_lt inside] at hit

/-- **The endpoint budget loses exactly one at equal nontrivial run and gap counts.**
For $n>0$ runs, freely place exactly $a$ long runs and $b$ short gaps on the same
cycle. The greatest short-gap contribution is twice the smaller count, except
when $0<a=b<n$, when precisely one potential miss is unattainable. The conclusion
includes realizing placements, not only an upper bound for given marks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, univariate polynomial tests, p. 14. Vadhan's univariate root bound concerns
independently sampled keys. This sharp dependent-key placement bound for the short-gap term is
derived here. -/
theorem optimum (n a b : ℕ) (pn : 0 < n) (ha : a ≤ n) (hb : b ≤ n) :
    IsGreatest {s | ∃ L S : Finset ℕ,L⊆range n ∧ S⊆range n ∧ L.card=a ∧ S.card=b ∧
      score n L S=s} (2*min a b-(if a=b ∧ 0<a ∧ a<n then 1 else 0)) := by
  classical
  have bound (L S : Finset ℕ) (hl : L⊆range n) (hs : S⊆range n) (la : L.card=a) (sb : S.card=b) :
      score n L S≤2*min a b-(if a=b ∧ 0<a ∧ a<n then 1 else 0) := by
    let R := L.image (fun i ↦ (i+1)%n); obtain ⟨ra,_⟩ := rotate pn L hl; change R.card=_ at ra
    have x := card_le_card (inter_subset_left (s₁:=L) (s₂:=S))
    have y := card_le_card (inter_subset_right (s₁:=L) (s₂:=S))
    have u := card_le_card (inter_subset_left (s₁:=R) (s₂:=S))
    have v := card_le_card (inter_subset_right (s₁:=R) (s₂:=S))
    change (L∩S).card+(R∩S).card≤_; split_ifs with exc
    · by_contra! high
      have lx : L∩S=L := eq_of_subset_of_card_le inter_subset_left (by omega)
      have sx : L∩S=S := eq_of_subset_of_card_le inter_subset_right (by omega)
      have rx : R∩S=R := eq_of_subset_of_card_le inter_subset_left (by omega)
      have sy : R∩S=S := eq_of_subset_of_card_le inter_subset_right (by omega)
      have eq := (rx.symm.trans sy).trans (sx.symm.trans lx)
      have all := full L hl (card_pos.mp (by omega)) (fun i hi ↦ eq ▸ mem_image_of_mem _ hi)
      rw [all,card_range] at la; omega
    · omega
  refine ⟨?_,?_⟩
  · let L := range a; let R := L.image (fun i ↦ (i+1)%n)
    have hl : L⊆range n := range_mono ha; have la : L.card=a := card_range _
    obtain ⟨ra,hr⟩ := rotate pn L hl; change R.card=L.card at ra; change R⊆range n at hr
    by_cases all : a=n
    · have eq : R=range n := eq_of_subset_of_card_le hr (by rw [ra,la,card_range,all])
      have el : L=range n := congrArg range all
      refine ⟨L,range b,hl,range_mono hb,la,card_range _,?_⟩
      change (L∩range b).card+(R∩range b).card=_
      rw [el,eq,inter_eq_right.mpr (range_mono hb),card_range]; split_ifs <;> omega
    · have shape : R=Ico 1 (a+1) := by
        ext j; constructor
        · intro h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h; have lt := mem_range.mp hi
          rw [Nat.mod_eq_of_lt (show i+1<n by omega)]; exact mem_Ico.mpr ⟨by omega,by omega⟩
        · intro h
          obtain ⟨l,u⟩ := mem_Ico.mp h
          refine mem_image.mpr ⟨j-1,mem_range.mpr (by omega),?_⟩
          rw [show j-1+1=j by omega,Nat.mod_eq_of_lt (by omega)]
      by_cases ord : a<b
      · have left : L⊆range b := range_mono ord.le
        have right : R⊆range b := by
          rw [shape]; intro i hi
          exact mem_range.mpr (by have z := (mem_Ico.mp hi).2; omega)
        refine ⟨L,range b,hl,range_mono hb,la,card_range _,?_⟩
        change (L∩_).card+(R∩_).card=_
        rw [inter_eq_left.mpr left,inter_eq_left.mpr right,ra,la]
        split_ifs <;> omega
      · by_cases lt : b<a
        · let S := Ico 1 (b+1)
          have left : S⊆L := by
            intro i hi; have v := (mem_Ico.mp hi).2
            exact mem_range.mpr (by omega)
          have right : S⊆R := by
            rw [shape]; intro i hi; obtain ⟨v,w⟩ := mem_Ico.mp hi
            exact mem_Ico.mpr ⟨v,by omega⟩
          have size : S.card=b := by simp [S]
          refine ⟨L,S,hl,left.trans hl,la,size,?_⟩
          change (L∩S).card+(R∩S).card=_
          rw [inter_eq_right.mpr left,inter_eq_right.mpr right,size]
          split_ifs <;> omega
        · have eq : b=a := by omega
          subst b; have shape' : R∩L=Ico 1 a := by
            rw [shape]; ext i; simp only [L,mem_inter,mem_Ico,mem_range]; omega
          refine ⟨L,L,hl,hl,la,la,?_⟩; change (L∩L).card+(R∩L).card=_
          rw [inter_self,la,shape',Nat.card_Ico]; split_ifs <;> omega
  · rintro s ⟨L,S,hl,hs,la,sb,rfl⟩; exact bound L S hl hs la sb

end MathlibExt.Combinatorics.StrideThreeRootGapPlacement
