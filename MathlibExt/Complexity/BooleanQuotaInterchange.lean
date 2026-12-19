/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

private def passes (m n p q : ℕ) (A : ℕ → ℕ → Bool) : Prop :=
  p ≤ ((range m).filter (fun i => q ≤ ((range n).filter (fun j => A i j)).card)).card

private lemma witness {m n p q : ℕ} (pm : p ≤ m) (hp : 2 ≤ p) (hq : 0 < q) (qn : q < n) :
    ∃ A,passes m n p q A ∧ ¬passes n m q p (fun j i => A i j) := by
  classical
  let U := insert q (range (q-1)); let B := fun i => if i=0 then U else range q
  let A := fun (i j : ℕ) => decide (i<p ∧ j∈B i)
  have size i : (B i).card=q := by
    by_cases e : i=0
    · simp [B,e,U,show ¬q<q-1 by omega]; omega
    · simp [B,e]
  have inside i : B i⊆range n := by
    intro j h; by_cases e : i=0
    · simp only [B,e,ite_true,U,mem_insert,mem_range] at h; exact mem_range.mpr (by omega)
    · simp only [B,e,ite_false,mem_range] at h; exact mem_range.mpr (by omega)
  refine ⟨A,?_,?_⟩
  · change p≤#((range m).filter _); rw [←card_range p]; apply card_le_card
    intro i hi; have ip := mem_range.mp hi; refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    have e : (range n).filter (fun j => A i j)=B i := by
      ext j; simp only [A,decide_eq_true_eq,ip,true_and,mem_filter]
      exact and_iff_right_of_imp (fun h => inside i h)
    rw [e,size]
  · intro yes; let C := fun j => (range m).filter (fun i => A i j)
    have sparse : (range n).filter (fun j => p≤(C j).card)⊆range (q-1) := by
      intro j h; have cap : C j⊆range p := by
        intro i hi; exact mem_range.mpr (of_decide_eq_true (mem_filter.mp hi).2).1
      have eq := eq_of_subset_of_card_le cap (by simpa using (mem_filter.mp h).2)
      have row i (lt : i<p) : j∈B i := by
        have m : i∈C j := eq ▸ mem_range.mpr lt
        exact (of_decide_eq_true (mem_filter.mp m).2).2
      have u := row 0 (by omega); have v := row 1 (by omega)
      simp only [B,ite_true,U,mem_insert,mem_range] at u; simp [B] at v
      exact mem_range.mpr (by omega)
    have s := card_le_card sparse; rw [card_range] at s; change q≤#((range n).filter _) at yes
    exact (show q-1<q by omega).not_ge (yes.trans s)

/-- **Only the extreme nontrivial Boolean quotas commute on every rectangular table.**
On an $m$-by-$n$ bit table ask whether at least $p$ rows pass the $q$-ones quota. Compare
with the decision requiring at least $q$ columns to pass the $p$-ones quota. For positive
quotas within the dimensions, these decisions agree universally exactly when a dimension
is one, both quotas are one, or both quotas equal their respective dimensions. When
$p\ge2$ and $q<n$, some table passes only the row-first test; the reversed condition gives
a witness in the other direction.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definitions 2.1–2.2, pp. 43–44, introduce majority and the two extreme
Boolean gates. The interchange classification for arbitrary positive quotas is proved here. -/
theorem boolean_quota_interchange (m n p q : ℕ) (hp : 0 < p) (pm : p ≤ m)
    (hq : 0 < q) (qn : q ≤ n) :
    let test := fun a b u v (A : ℕ → ℕ → Bool) => u ≤ ((range a).filter
      (fun i => v ≤ ((range b).filter (fun j => A i j)).card)).card
    let flip := fun (A : ℕ → ℕ → Bool) j i => A i j
    ((∀ A,test m n p q A ↔ test n m q p (flip A)) ↔
      m=1 ∨ n=1 ∨ (p=1 ∧ q=1) ∨ (p=m ∧ q=n)) ∧
      (2≤p → q<n → ∃ A,test m n p q A ∧ ¬test n m q p (flip A)) ∧
      (2≤q → p<m → ∃ A,test n m q p (flip A) ∧ ¬test m n p q A) := by
  classical
  intro test flip
  have rev (lo : 2≤q) (lt : p<m) := witness qn lo hp lt
  refine ⟨⟨?_,?_⟩,fun h l => witness pm h hq l,?_⟩
  · intro all; by_contra! bad
    by_cases pp : 2≤p ∧ q<n
    · obtain ⟨A,h,l⟩ := witness pm pp.1 hq pp.2; exact l ((all A).mp h)
    · obtain ⟨A,h,l⟩ := rev (by omega) (by omega); exact l ((all (flip A)).mpr h)
  · intro h A
    have any (s : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
        1≤(s.filter f).card ↔ ∃ i∈s,f i := by
          change 0<(s.filter f).card ↔ _; rw [card_pos]; simp [Finset.Nonempty]
    have every (s : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
        s.card≤(s.filter f).card ↔ ∀ i∈s,f i := by
      constructor
      · intro le i hi; have e := eq_of_subset_of_card_le (filter_subset f s) le
        exact (mem_filter.mp (e ▸ hi)).2
      · intro all; rw [filter_eq_self.mpr all]
    rcases h with rfl|rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have z : p=1 := by omega
      subst p; dsimp only [test,flip]; simp_rw [any]; simp
    · have z : q=1 := by omega
      subst q; dsimp only [test,flip]; simp_rw [any]; simp
    · dsimp only [test,flip]; simp_rw [any]; exact ⟨fun ⟨i,h,j,g,e⟩ => ⟨j,g,i,h,e⟩,
        fun ⟨j,g,i,h,e⟩ => ⟨i,h,j,g,e⟩⟩
    · have rule k (f : ℕ → Prop) [DecidablePred f] : k≤((range k).filter f).card ↔ _ :=
        (card_range k) ▸ every (range k) f
      dsimp only [test,flip]; simp_rw [rule]; exact ⟨fun h j g i u => h i u j g,
        fun h i u j g => h j g i u⟩
  · intro lo lt; obtain ⟨A,h,l⟩ := rev lo lt; exact ⟨flip A,h,l⟩

end MathlibExt.Probability
