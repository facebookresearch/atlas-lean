/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

private abbrev Idx (n d : ℕ) := {S : Finset (Fin n) // S.card ≤ d}
private def val {n d : ℕ} (a : Idx n d → ZMod 2) (x : Finset (Fin n)) :=
  ∑ i, if i.val ⊆ x then a i else 0
private lemma hits {n d : ℕ} (a : Idx n d → ZMod 2) (ne : a ≠ 0) :
    2^(n-d) ≤ (univ.filter fun x => val a x ≠ 0).card := by
  classical
  have existsA : (univ.filter fun i => a i≠0).Nonempty := by
    by_contra! h; apply ne; funext i; by_contra bad
    have mem : i ∈ univ.filter (fun j => a j≠0) := mem_filter.mpr ⟨mem_univ _,bad⟩
    rw [h] at mem; exact notMem_empty _ mem
  obtain ⟨s,hs,maximal⟩ := exists_max_image _ (fun i : Idx n d => i.val.card) existsA
  have s0 := (mem_filter.mp hs).2
  have line (R : Finset (Fin n)) (dis : R ⊆ s.valᶜ) :
      ∑ T ∈ s.val.powerset, val a (T∪R) = a s := by
    dsimp [val]; rw [sum_comm,sum_eq_single s]
    · have cond T (ht : T ∈ s.val.powerset) : s.val ⊆ T∪R ↔ T=s.val := by
        constructor
        · intro h; apply (mem_powerset.mp ht).antisymm; intro i hi
          exact (mem_union.mp (h hi)).resolve_right fun hr => (mem_compl.mp (dis hr)) hi
        · rintro rfl; exact subset_union_left
      apply (sum_congr rfl (fun T ht => if_congr (cond T ht) rfl rfl)).trans; simp
    · intro i _ diff; by_cases zero : a i=0
      · simp [zero]
      have out : ¬s.val ⊆ i.val := by
        intro inc; have le := maximal i (mem_filter.mpr ⟨mem_univ _,zero⟩)
        exact diff (Subtype.ext (eq_of_subset_of_card_le inc le).symm)
      by_cases reach : i.val ⊆ s.val∪R
      · have cond T (ht : T ∈ s.val.powerset) : i.val ⊆ T∪R ↔ i.val∩s.val ⊆ T := by
          constructor
          · intro h t mem; exact (mem_union.mp (h (mem_inter.mp mem).1)).resolve_right
              fun hr => (mem_compl.mp (dis hr)) (mem_inter.mp mem).2
          · intro h t mem; rcases mem_union.mp (reach mem) with yes|yes
            · exact mem_union_left _ (h (mem_inter.mpr ⟨mem,yes⟩))
            · exact mem_union_right _ yes
        rw [show (∑ T ∈ s.val.powerset, if i.val ⊆ T∪R then a i else 0) =
            ∑ T ∈ Icc (i.val∩s.val) s.val,a i by
          calc _ = ∑ T ∈ s.val.powerset, if i.val∩s.val ⊆ T then a i else 0 :=
                 sum_congr rfl fun T ht => if_congr (cond T ht) rfl rfl
               _ = _ := by rw [← sum_filter]; congr 1; ext T; simp [and_comm]]
        have lt : (i.val∩s.val).card < s.val.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨inter_subset_right,fun eq => out (eq ▸ inter_subset_left)⟩)
        simp [card_Icc_finset inter_subset_right,nsmul_eq_mul,show (2:ZMod 2)=0 by decide,
          show s.val.card-(i.val∩s.val).card ≠ 0 by omega]
      · exact sum_eq_zero fun T ht =>
          ite_eq_right (fun h => reach (h.trans (union_subset_union_left (mem_powerset.mp ht))))
    · simp
  have ex (R : s.valᶜ.powerset) : ∃ T ∈ s.val.powerset, val a (T∪R.val) ≠ 0 := by
    by_contra! h; exact s0 ((line R (mem_powerset.mp R.property)).symm.trans (sum_eq_zero h))
  choose T sub nz using ex
  let push (R : s.valᶜ.powerset) : ↑(univ.filter fun x => val a x≠0) :=
    ⟨T R ∪ R.val,mem_filter.mpr ⟨mem_univ _,nz R⟩⟩
  have inv R : (push R).val \ s.val = R.val := by
    ext i; have p := mem_powerset.mp (sub R); have q := mem_powerset.mp R.property
    simp only [push,mem_sdiff,mem_union]; constructor
    · rintro ⟨h,nin⟩; exact h.resolve_left fun hh => nin (p hh)
    · intro hi; exact ⟨Or.inr hi,mem_compl.mp (q hi)⟩
  have bound := Fintype.card_le_of_injective push fun R R' h => Subtype.ext (by
    rw [← inv R, ← inv R',h])
  simp only [Fintype.card_coe,card_powerset,card_compl,Fintype.card_fin] at bound
  exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le_sub_left s.property n)).trans bound

open Classical in
/-- **Uniform evaluation samples identify low-degree binary polynomials.**
On $n$ bits allow all squarefree monomials of degree at most $d$; write $D$ for their count.
Among ordered samples of $m$ inputs, at most $(2^D-1)(2^n-2^{\max\{n-d,0\}})^m$ fail to
distinguish all coefficient vectors over the binary field. A sample distinguishes them if
any two different vectors give different evaluations at some sampled point. Inputs may
repeat. Dividing the count by $2^{nm}$ gives a failure-probability bound for independent
uniform samples, simultaneously for every target polynomial.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 6.30(a), p. 167, asks for high-probability uniqueness from
sufficiently many examples for a fixed bounded-degree polynomial. The stated explicit count of
samples failing simultaneous identification of coefficient vectors is proved here; no runtime
is claimed. -/
theorem binary_polynomial_sample_recovery (n d m : ℕ) :
    let I := {S : Finset (Fin n) // S.card ≤ d}
    let eval := fun (a : I → ZMod 2) (x : Finset (Fin n)) => ∑ i, if i.val ⊆ x then a i else 0
    (univ.filter fun xs : Fin m → Finset (Fin n) =>
      ∃ a b, a ≠ b ∧ ∀ j, eval a (xs j)=eval b (xs j)).card ≤
      (2^Fintype.card I-1)*(2^n-2^(n-d))^m := by
  classical
  intro I eval
  let bad (a : I → ZMod 2) := univ.filter fun x => eval a x=0
  have sub : (univ.filter fun xs : Fin m → Finset (Fin n) =>
      ∃ a b, a ≠ b ∧ ∀ j, eval a (xs j)=eval b (xs j)) ⊆
      (univ.erase (0 : I → ZMod 2)).biUnion (fun a =>
        Fintype.piFinset (fun _ : Fin m => bad a)) := by
    intro xs h; obtain ⟨a,b,ne,eq⟩ := (mem_filter.mp h).2
    apply mem_biUnion.mpr; refine ⟨a-b,by simp [sub_ne_zero.mpr ne],?_⟩
    apply Fintype.mem_piFinset.mpr; intro j; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    have pt i : (if i.val ⊆ xs j then (a-b) i else 0) =
        (if i.val ⊆ xs j then a i else 0)-(if i.val ⊆ xs j then b i else 0) := by split <;> simp_all
    change (∑ i, _) = 0; simp_rw [pt]; rw [sum_sub_distrib]; exact sub_eq_zero.mpr (eq j)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _a ∈ univ.erase (0 : I → ZMod 2),(2^n-2^(n-d))^m := by
         apply sum_le_sum; intro a ha; rw [Fintype.card_piFinset_const]; apply Nat.pow_le_pow_left
         have lb := hits a (mem_erase.mp ha).1
         have part := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin n))))
           (fun x => eval a x=0)
         change (bad a).card + (univ.filter fun x => val a x≠0).card = _ at part
         simp only [card_univ,Fintype.card_finset,Fintype.card_fin] at part; omega
       _ = _ := by simp [card_erase_of_mem,ZMod.card]

end MathlibExt.Complexity
