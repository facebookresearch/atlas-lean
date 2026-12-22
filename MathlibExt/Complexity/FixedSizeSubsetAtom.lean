/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private def law {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (p : I → ℝ)
    (W : Finset I → ℝ) := (∀ s,0≤W s) ∧ (∑ s,W s)=1 ∧ (∀ s,s.card≠k → W s=0) ∧
    ∀ i,(∑ s with i∈s,W s)=p i

private def vertex {I : Type*} [DecidableEq I] (s : Finset I) (i : I) : ℝ := if i∈s then 1 else 0

private lemma addAtom {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} {y : I → ℝ}
    {W : Finset I → ℝ} (h : law k y W) (S : Finset I) (size : S.card = k) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : law k (fun i => t * vertex S i + (1-t) * y i)
      (fun s => (if s=S then t else 0)+(1-t)*W s) := by
  classical
  refine ⟨fun s => add_nonneg (by split_ifs <;> first | exact ht.1 | rfl)
    (mul_nonneg (sub_nonneg.mpr ht.2) (h.1 s)),?_,?_,?_⟩
  · rw [sum_add_distrib,←mul_sum,h.2.1]; simp
  · intro s ne; change (if s=S then t else 0)+(1-t)*W s=0
    rw [h.2.2.1 _ ne,ite_eq_right (fun (e : s=S) => ne ((congrArg card e).trans size))]; ring
  · intro i; rw [sum_add_distrib,←mul_sum,h.2.2.2]; simp [vertex,mul_ite]

private lemma residual {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} {p : I → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (sum : (∑ i, p i) = k) {S : Finset I} (size : S.card = k)
    {t : ℝ} (lt : t < 1) (bound : ∀ i, t ≤ if i ∈ S then p i else 1 - p i) :
    let q := fun i => (p i-t*vertex S i)/(1-t)
    (∀ i,q i∈Set.Icc (0:ℝ) 1) ∧ (∑ i,q i)=k ∧ ∀ i,p i=t*vertex S i+(1-t)*q i := by
  intro q; have d := sub_pos.mpr lt
  refine ⟨?_,?_,?_⟩
  · intro i; have b := bound i; dsimp only [q,vertex]; split_ifs at b ⊢ <;>
      exact ⟨div_nonneg (by linarith only [b,(hp i).1]) d.le,
        (div_le_one d).mpr (by linarith only [b,(hp i).2])⟩
  · dsimp only [q]; rw [←sum_div,sum_sub_distrib,←mul_sum,sum]; simp [vertex,size]; field_simp
  · intro i; dsimp only [q]; field_simp; ring

private theorem realize {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (k : ℕ) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (sum : (∑ i, p i) = k) : ∃ W, law k p W := by
  classical
  let frac := fun x : I → ℝ => univ.filter fun i => x i≠0 ∧ x i≠1
  induction count : (frac p).card using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    let A := univ.filter (fun i => p i=1); let B := univ.filter (fun i => 0<p i)
    have sub : A⊆B := by intro i m; have e := (mem_filter.mp m).2; simp [B,e]
    have bounds : A.card≤k ∧ k≤B.card := by
      have lo := sum_le_sum (s := univ) (fun i _ => (show (if i∈A then (1:ℝ) else 0)≤p i by
        split_ifs with h; · exact ((mem_filter.mp h).2).ge
        exact (hp i).1))
      have up := sum_le_sum (s := univ) (fun i _ => (show p i≤ if i∈B then (1:ℝ) else 0 by
        split_ifs with h; · exact (hp i).2
        exact le_of_not_gt fun pos => h (mem_filter.mpr ⟨mem_univ _,pos⟩)))
      simp only [sum_boole,filter_mem_eq_inter,univ_inter,sum] at lo up
      exact_mod_cast And.intro lo up
    have space : k-A.card≤(B\A).card := by rw [card_sdiff_of_subset sub]; omega
    obtain ⟨C,hc,cs⟩ := exists_subset_card_eq (s := B\A) space
    let S := A∪C; have incA : A⊆S := subset_union_left
    have incB : S⊆B := union_subset sub (hc.trans sdiff_subset)
    have sz : S.card=k := by
      have dis : Disjoint A C := disjoint_left.mpr (fun i hi ci => (mem_sdiff.mp (hc ci)).2 hi)
      rw [card_union_of_disjoint dis,cs]; omega
    let h := fun i => if i∈S then p i else 1-p i
    obtain ⟨i,_,mi⟩ := exists_min_image univ h univ_nonempty
    have least j : h i≤h j := mi j (mem_univ _)
    have pos j : 0<h j := by
      dsimp only [h]; split_ifs with m
      · exact (mem_filter.mp (incB m)).2
      · exact sub_pos.mpr ((hp j).2.lt_of_ne (fun e => m (incA (mem_filter.mpr ⟨mem_univ _,e⟩))))
    have top j : h j≤1 := by dsimp only [h]; split_ifs <;> linarith only [(hp j).1,(hp j).2]
    by_cases one : h i=1
    · have all j : p j=vertex S j := by
        have e := le_antisymm (top j) ((one ▸ least j) : 1≤h j); dsimp only [h,vertex] at *
        split_ifs at e ⊢ <;> linarith
      refine ⟨fun s => if s=S then 1 else 0,fun s => by dsimp only; split_ifs <;> norm_num,by simp,
        ?_,?_⟩
      · intro s ne; exact ite_eq_right (fun (e : s=S) => ne ((congrArg card e).trans sz))
      · intro j; rw [all]; simp [vertex]
    · let t := h i; have lt := (top i).lt_of_ne one
      let q := fun j => (p j-t*vertex S j)/(1-t)
      obtain ⟨unitQ,sumQ,link⟩ := residual hp sum sz lt least
      have subF : frac q⊆(frac p).erase i := by
        intro j m; obtain ⟨nz,no⟩ := (mem_filter.mp m).2
        have transfer := link j; change p j=t*vertex S j+(1-t)*q j at transfer
        have nzp : p j≠0 := by
          intro e; by_cases yes : j∈S
          · exact (pos j).ne' (by simpa [h,yes] using e)
          · apply nz; simp [q,vertex,yes,e]
        have nop : p j≠1 := by
          intro e; have yes := incA (mem_filter.mpr ⟨mem_univ j,e⟩)
          apply no; simp [q,vertex,yes,e,sub_ne_zero.mpr (show 1≠t from (ne_of_gt lt))]
        have ji : j≠i := by
          rintro rfl; by_cases a : j∈S
          · exact nz (by simp [q,t,h,vertex,a])
          · exact no (by simp [q,t,h,vertex,a,nzp])
        exact mem_erase.mpr ⟨ji,mem_filter.mpr ⟨mem_univ _,nzp,nop⟩⟩
      have fi : i∈frac p := by
        have v := pos i; dsimp only [h] at one v; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
        by_cases yes : i∈S
        · rw [ite_eq_left yes] at one v; exact ⟨v.ne',one⟩
        · rw [ite_eq_right yes] at one v
          constructor <;> intro e <;> rw [e] at one v <;> simp at one v
      have fewer : (frac q).card<n := by
        rw [←count]; exact (card_le_card subF).trans_lt (card_erase_lt_of_mem fi)
      obtain ⟨W,ok⟩ := ih _ fewer q unitQ sumQ rfl
      have out := addAtom ok S sz t ⟨(pos i).le,lt.le⟩
      change law k (fun i => t*vertex S i+(1-t)*q i) _ at out
      rw [←funext link] at out; exact ⟨_,out⟩

/-- **Largest possible fixed-size subset atom from its one-label inclusion rates.**
On a nonempty finite label set, prescribe rates in $[0,1]$ summing to an integer $k$
and an arbitrary $k$-subset $S$. Among laws supported on subsets of exactly $k$ labels
with those marginals, the largest mass at $S$ is the minimum of the required inclusion
rates inside $S$ and the required exclusion rates outside. Zero and unit rates are
allowed. The extremizing law need not be a product law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, includes uniform sampling on Hamming layers.
The extremal cell mass with prescribed unequal inclusion rates is proved here. -/
theorem fixed_size_subset_atom {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (k : ℕ) (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (sum : (∑ i, p i) = k)
    (S : Finset I) (size : S.card = k) :
    let h := fun i => if i∈S then p i else 1-p i
    IsGreatest {t | ∃ W : Finset I → ℝ,(∀ s,0≤W s) ∧ (∑ s,W s)=1 ∧
      (∀ s,s.card≠k → W s=0) ∧ (∀ i,(∑ s with i∈s,
        W s)=p i) ∧ W S=t} (univ.inf' univ_nonempty h) := by
  classical
  intro h; let t := univ.inf' univ_nonempty h
  have upper W (hW : law k p W) : W S≤t := by
    apply le_inf'; intro i _; by_cases v : i∈S
    · change W S≤ if i∈S then p i else 1-p i; rw [ite_eq_left v,←hW.2.2.2 i]
      exact single_le_sum (fun j _ => hW.1 j) (mem_filter.mpr ⟨mem_univ _,v⟩)
    · change W S≤ if i∈S then p i else 1-p i; rw [ite_eq_right v,←hW.2.2.2 i,←hW.2.1]
      have sum := sum_filter_add_sum_filter_not (s := univ) (p := fun s : Finset I => i∈s) W
      have m : S∈univ.filter (fun s : Finset I => i∉s) := mem_filter.mpr ⟨mem_univ _,v⟩
      have one := single_le_sum (f := W) (fun j _ => hW.1 j) m; linarith
  obtain ⟨i,_,eq⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty h
  have le j : t≤h j := inf'_le _ (mem_univ _)
  have non : 0≤t := by
    rw [show t=h i from eq]; dsimp only [h]; split_ifs <;> linarith only [(hp i).1,(hp i).2]
  have top : t≤1 := by
    rw [show t=h i from eq]; dsimp only [h]; split_ifs <;> linarith only [(hp i).1,(hp i).2]
  have attain : ∃ W,law k p W ∧ t≤W S := by
    rcases top.eq_or_lt with e|lt
    · have id i : p i=vertex S i := by
        have m := le i; rw [e] at m; dsimp only [h,vertex] at *
        split_ifs at m ⊢ <;> linarith only [m,(hp i).1,(hp i).2]
      refine ⟨fun s => if s=S then 1 else 0,⟨fun s => by dsimp only; split_ifs <;> norm_num,
        by simp,?_,?_⟩,by simpa using top⟩
      · intro s ne; exact ite_eq_right (fun (h : s=S) => ne ((congrArg card h).trans size))
      · intro j; rw [id]; simp [vertex]
    · obtain ⟨unit,total,link⟩ := residual hp sum size lt le
      obtain ⟨W,ok⟩ := realize k _ unit total
      have out := addAtom ok S size t ⟨non,lt.le⟩
      rw [←funext link] at out; refine ⟨_,out,?_⟩
      simp [mul_nonneg (sub_nonneg.mpr lt.le) (ok.1 S)]
  obtain ⟨W,ok,lb⟩ := attain
  exact ⟨⟨W,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,le_antisymm (upper W ok) lb⟩,fun _ ⟨W,a,b,c,d,
    e⟩ => e ▸ upper W ⟨a,b,c,d⟩⟩

end MathlibExt.Probability
