/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset

/-- **A quota interval characterizes when outside voters cannot change a core voting rule.**
Give voters nonnegative integer weights and accept when the supporting weight reaches $q$.
This is precisely a $k$-of-$H$ rule if every $k$-subset of $H$ reaches $q$ and every
$(k-1)$-subset, even with all outsiders, misses $q$, for $1\le k\le|H|$. For the six
weights $31,31,28,21,2,2$ with quota $58$, flipping each of the first three bits changes
32 of the 64 input profiles, while the other three flips change none. No profile has
weight exactly 58, so the tie convention does not affect these influences.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.9, p. 61, which asks to compute the six coordinate influences
of a specified weighted vote. The arbitrary-core quota characterization, tie-free robust
interval for those six weights, and the influence counts derived here are not asserted by the
book. -/
theorem protected_voting_quota :
    (∀ {I : Type} [Fintype I] [DecidableEq I] (w : I → ℕ) (H : Finset I) (k q : ℕ),
      0<k → k≤H.card → ((∀ S : Finset I, q≤∑ i∈S,w i ↔ k≤(S∩H).card) ↔
        (∀ U⊆H, U.card=k → q≤∑ i∈U,w i) ∧
        (∀ U⊆H, U.card=k-1 → (∑ i∈U∪Hᶜ,w i)<q))) ∧
      let w : Fin 6 → ℕ := ![31,31,28,21,2,2]
      let val := fun S : Finset (Fin 6) => ∑ i∈S,w i
      (∀ S, val S ≠ 58 ∧ (58≤val S ↔ 2≤(S∩{0,1,2}).card)) ∧
        ∀ i : Fin 6, (univ.filter (fun S : Finset (Fin 6) =>
          decide (58 ≤ val S) != decide (58 ≤ val (if i∈S then S.erase i else insert i S)))).card =
            if i.val<3 then 32 else 0 := by
  constructor
  · intro I _ _ w H k q hk kh
    have inclusion (U : Finset I) (hU : U⊆H) : (U∪Hᶜ)∩H=U := by
      ext i; by_cases h : i∈U
      · simp [h,hU h]
      · by_cases t : i∈H <;> simp [h,t]
    constructor
    · intro eq; constructor
      · intro U hu size; exact (eq U).mpr (by simp [inter_eq_left.mpr hu,size])
      · intro U hu size; apply lt_of_not_ge; intro reaches
        have h := (eq (U∪Hᶜ)).mp reaches; rw [inclusion U hu,size] at h; omega
    · rintro ⟨win,lose⟩ S; constructor
      · intro pos; by_contra! small
        obtain ⟨U,sub,subH,size⟩ := exists_subsuperset_card_eq
          (inter_subset_right (s₁ := S) (s₂ := H))
          (by omega : (S∩H).card≤k-1) (by omega : k-1≤H.card)
        have sub' : S ⊆ U∪Hᶜ := by
          intro i hi; by_cases t : i∈H
          · exact mem_union_left _ (sub (mem_inter.mpr ⟨hi,t⟩))
          · exact mem_union_right _ (mem_compl.mpr t)
        exact (Nat.not_le_of_gt (lose U subH size)) (pos.trans (sum_le_sum_of_subset sub'))
      · intro size; obtain ⟨U,sub,num⟩ := exists_subset_card_eq size
        exact (win U (sub.trans inter_subset_right) num).trans
          (sum_le_sum_of_subset (sub.trans inter_subset_left))
  · decide +kernel

end MathlibExt.Complexity
