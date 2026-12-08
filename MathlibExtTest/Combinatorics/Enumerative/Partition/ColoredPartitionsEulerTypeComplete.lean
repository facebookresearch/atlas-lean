/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.ColoredPartitionsEulerTypeComplete

namespace MetaMathlibExt.ColoredPartitionsEulerTypeCompleteTest

-- Positive nonzero test for `ncard_constantBlockPartitions_eq_doubleCompositions` at `n = 2`:
-- The 3 constant-block partitions are `{{1, 1}}`, `{{1}, {1}}`, and `{{1}, {2}}`, matching
-- `p(2) + p(1) * p(1) = 2 + 1 = 3`.
example :
    {P : Multiset (Multiset ℕ) |
        (∀ b ∈ P, ∃ x c : ℕ, 0 < c ∧ b = Multiset.replicate c x) ∧ P.join.card = 2 ∧
          ∃ k : ℕ, P.join.toFinset = Finset.Icc 1 k}.ncard = 3 := by
  rw [ncard_constantBlockPartitions_eq_doubleCompositions]
  have hcard2 : Fintype.card (Nat.Partition 2) = 2 := by
    let p₁ : Nat.Partition 2 := ⟨{2}, by decide, by decide⟩
    let p₂ : Nat.Partition 2 := ⟨{1, 1}, by decide, by decide⟩
    have hpne : p₁ ≠ p₂ := by decide
    have hpu : (Finset.univ : Finset (Nat.Partition 2)) = {p₁, p₂} := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hsum := p.parts_sum
      induction h : p.parts using Multiset.induction_on with
      | empty => rw [h] at hsum; simp at hsum
      | cons a s _ =>
        have ha : 0 < a := p.parts_pos (h ▸ Multiset.mem_cons_self a s)
        induction hs : s using Multiset.induction_on with
        | empty =>
          rw [h, hs] at hsum; simp at hsum
          left; exact Nat.Partition.ext (by rw [h, hs, hsum]; rfl)
        | cons b t _ =>
          have hb : 0 < b :=
            p.parts_pos (h ▸ hs ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self b t))
          rw [h, hs] at hsum; simp at hsum
          have ht : t = 0 := by
            by_contra ht0
            obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero ht0
            have hdpos : 0 < d :=
              p.parts_pos (h ▸ hs ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hd))
            have hle : d ≤ t.sum := Multiset.le_sum_of_mem hd
            omega
          subst ht
          have hab : a = 1 ∧ b = 1 := by omega
          right; exact Nat.Partition.ext (by rw [h, hs, hab.1, hab.2]; rfl)
    rw [Fintype.card, hpu, Finset.card_pair hpne]
  let c₁ : Composition 2 := ⟨[2], by decide, by decide⟩
  let c₂ : Composition 2 := ⟨[1, 1], by decide, by decide⟩
  have hcne : c₁ ≠ c₂ := by decide
  have huniv : (Finset.univ : Finset (Composition 2)) = {c₁, c₂} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hsum := c.blocks_sum
    rcases h : c.blocks with _ | ⟨a, _ | ⟨b, _ | ⟨d, t⟩⟩⟩
    · rw [h] at hsum; simp at hsum
    · rw [h] at hsum; simp at hsum
      left; exact Composition.ext (by rw [h, hsum])
    · rw [h] at hsum; simp at hsum
      have ha : 0 < a := c.blocks_pos (h ▸ List.mem_cons_self ..)
      have hb : 0 < b := c.blocks_pos (h ▸ List.mem_cons_of_mem a (List.mem_cons_self ..))
      have hab : a = 1 ∧ b = 1 := by omega
      right; exact Composition.ext (by rw [h, hab.1, hab.2])
    · rw [h] at hsum
      have ha : 0 < a := c.blocks_pos (h ▸ List.mem_cons_self ..)
      have hb : 0 < b := c.blocks_pos (h ▸ List.mem_cons_of_mem a (List.mem_cons_self ..))
      have hd : 0 < d :=
        c.blocks_pos (h ▸ List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_self ..)))
      simp at hsum
      omega
  rw [huniv, Finset.sum_pair hcne]
  simp [c₁, c₂, hcard2]

-- Positive nonzero test for `generalized_euler_partition_theorem` (both conjuncts) at `n = 2`
-- with `S = {c | (∀ x ∈ c, 0 < x) ∧ c.length = 1}`:
-- First conjunct gives 1 = 1 (`{(2, [2])}` vs `{(1, [1]), (1, [1])}`);
-- Second conjunct gives 2 = 2 (`{(2, [1])}, {(2, [2])}` vs `{(2, [1])}, {(1, [1]), (1, [1])}`).
example :
    let S : Set (List ℕ) := {c | (∀ x ∈ c, 0 < x) ∧ c.length = 1}
    {M : Multiset (ℕ × List ℕ) | (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum = x.1 ∧
        (Even x.1 → ¬ ∀ y ∈ x.2, Even y)) ∧ (M.map Prod.fst).sum = 2}.ncard = 1 ∧
    {M : Multiset (ℕ × List ℕ) | (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum ≤ x.1 ∧
        (Even x.1 → ¬ ∀ y ∈ x.2, Even y)) ∧ (M.map Prod.fst).sum = 2}.ncard = 2 := by
  intro S
  have hS : ∀ c ∈ S, ∀ x ∈ c, 0 < x := fun _ hc => hc.1
  have hdouble : ∀ c ∈ S, c.map (2 * ·) ∈ S := by
    rintro c ⟨hpos, hlen⟩
    refine ⟨fun y hy => ?_, by simpa using hlen⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have := hpos z hz; omega
  have hhalf : ∀ c ∈ S, (∀ x ∈ c, Even x) → c.map (· / 2) ∈ S := by
    rintro c ⟨hpos, hlen⟩ hev
    refine ⟨fun y hy => ?_, by simpa using hlen⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have := hpos z hz
    obtain ⟨k, rfl⟩ := hev z hz
    omega
  obtain ⟨h1, h2⟩ := generalized_euler_partition_theorem S hS hdouble hhalf 2
  rw [← h1, ← h2]
  constructor
  · have hset :
        {M : Multiset (ℕ × List ℕ) | M.Nodup ∧ (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum = x.1) ∧
          (M.map Prod.fst).sum = 2} = {{(2, [2])}} := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hnd, hM, hsum⟩
        have hcard : M.card = 1 := by
          induction M using Multiset.induction_on with
          | empty => simp at hsum
          | cons x M' _ =>
            induction M' using Multiset.induction_on with
            | empty => simp
            | cons y M'' _ =>
              have hx1 : 0 < x.1 := (hM x (Multiset.mem_cons_self ..)).1
              have hy1 : 0 < y.1 := (hM y (Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..))).1
              simp only [Multiset.map_cons, Multiset.sum_cons] at hsum
              have hxy1 : x.1 = 1 ∧ y.1 = 1 := by omega
              have hxs : x.2 = [1] := by
                obtain ⟨_, ⟨_, hlen⟩, hxs⟩ := hM x (Multiset.mem_cons_self ..)
                cases hc : x.2 with
                | nil => simp [hc] at hlen
                | cons a t =>
                  simp only [hc, List.length_cons, List.sum_cons] at hlen hxs
                  have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
                  subst ht; simp at hxs; simp [show a = 1 by omega]
              have hys : y.2 = [1] := by
                obtain ⟨_, ⟨_, hlen⟩, hys⟩ :=
                  hM y (Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..))
                cases hc : y.2 with
                | nil => simp [hc] at hlen
                | cons a t =>
                  simp only [hc, List.length_cons, List.sum_cons] at hlen hys
                  have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
                  subst ht; simp at hys; simp [show a = 1 by omega]
              have hxeq : x = y := Prod.ext (by omega) (by rw [hxs, hys])
              have hnotmem := (Multiset.nodup_cons.mp hnd).1
              exact False.elim (hnotmem (hxeq ▸ Multiset.mem_cons_self ..))
        obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hcard
        simp only [Multiset.map_singleton, Multiset.sum_singleton] at hsum
        obtain ⟨_, ⟨_, hlen⟩, hxs⟩ := hM x (Multiset.mem_singleton_self x)
        have hx2 : x.2 = [2] := by
          cases hc : x.2 with
          | nil => simp [hc] at hlen
          | cons a t =>
            simp only [hc, List.length_cons, List.sum_cons] at hlen hxs
            have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst ht; simp at hxs; simp [show a = 2 by omega]
        rw [show x = (2, [2]) from Prod.ext hsum hx2]
      · rintro rfl
        refine ⟨by decide, fun x hx => ?_, by decide⟩
        rw [Multiset.mem_singleton.mp hx]
        exact ⟨by decide, ⟨fun y hy => by simp at hy; omega, rfl⟩, rfl⟩
    rw [hset, Set.ncard_singleton]
  · have hset :
        {M : Multiset (ℕ × List ℕ) | M.Nodup ∧ (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum ≤ x.1) ∧
          (M.map Prod.fst).sum = 2} = {{(2, [1])}, {(2, [2])}} := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hnd, hM, hsum⟩
        have hcard : M.card = 1 := by
          induction M using Multiset.induction_on with
          | empty => simp at hsum
          | cons x M' _ =>
            induction M' using Multiset.induction_on with
            | empty => simp
            | cons y M'' _ =>
              have hx1 : 0 < x.1 := (hM x (Multiset.mem_cons_self ..)).1
              have hy1 : 0 < y.1 := (hM y (Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..))).1
              simp only [Multiset.map_cons, Multiset.sum_cons] at hsum
              have hxy1 : x.1 = 1 ∧ y.1 = 1 := by omega
              have hxs : x.2 = [1] := by
                obtain ⟨_, ⟨hpos, hlen⟩, hxs⟩ := hM x (Multiset.mem_cons_self ..)
                cases hc : x.2 with
                | nil => simp [hc] at hlen
                | cons a t =>
                  have ha : 0 < a := hpos a (hc ▸ List.mem_cons_self ..)
                  simp only [hc, List.length_cons, List.sum_cons] at hlen hxs
                  have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
                  subst ht; simp at hxs; simp [show a = 1 by omega]
              have hys : y.2 = [1] := by
                obtain ⟨_, ⟨hpos, hlen⟩, hys⟩ :=
                  hM y (Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..))
                cases hc : y.2 with
                | nil => simp [hc] at hlen
                | cons a t =>
                  have ha : 0 < a := hpos a (hc ▸ List.mem_cons_self ..)
                  simp only [hc, List.length_cons, List.sum_cons] at hlen hys
                  have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
                  subst ht; simp at hys; simp [show a = 1 by omega]
              have hxeq : x = y := Prod.ext (by omega) (by rw [hxs, hys])
              have hnotmem := (Multiset.nodup_cons.mp hnd).1
              exact False.elim (hnotmem (hxeq ▸ Multiset.mem_cons_self ..))
        obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hcard
        simp only [Multiset.map_singleton, Multiset.sum_singleton] at hsum
        obtain ⟨_, ⟨hpos, hlen⟩, hxs⟩ := hM x (Multiset.mem_singleton_self x)
        cases hc : x.2 with
        | nil => simp [hc] at hlen
        | cons a t =>
          have ha : 0 < a := hpos a (hc ▸ List.mem_cons_self ..)
          simp only [hc, List.length_cons, List.sum_cons] at hlen hxs
          have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ht; simp at hxs
          have ha12 : a = 1 ∨ a = 2 := by omega
          rcases ha12 with rfl | rfl
          · left; rw [show x = (2, [1]) from Prod.ext hsum hc]
          · right; rw [show x = (2, [2]) from Prod.ext hsum hc]
      · rintro (rfl | rfl)
        · refine ⟨by decide, fun x hx => ?_, by decide⟩
          rw [Multiset.mem_singleton.mp hx]
          exact ⟨by decide, ⟨fun y hy => by simp at hy; omega, rfl⟩, by decide⟩
        · refine ⟨by decide, fun x hx => ?_, by decide⟩
          rw [Multiset.mem_singleton.mp hx]
          exact ⟨by decide, ⟨fun y hy => by simp at hy; omega, rfl⟩, by decide⟩
    rw [hset, Set.ncard_pair (by decide)]

-- Positive nonzero test for `euler_partition_theorem_restrictedCompositions` at `ℓ = 2, n = 2`:
-- Both sides equal 2 (`{(2, [2])}, {(2, [1, 1])}` vs `{(2, [1, 1])}, {(1, [1]), (1, [1])}`).
example :
    {M : Multiset (ℕ × List ℕ) | (∀ x ∈ M, 0 < x.1 ∧ (∀ y ∈ x.2, 0 < y) ∧
        x.2.length ≤ 2 ∧ x.2.sum = x.1 ∧ (Even x.1 → ¬ ∀ y ∈ x.2, Even y)) ∧
        (M.map Prod.fst).sum = 2}.ncard = 2 := by
  rw [← euler_partition_theorem_restrictedCompositions 2 2]
  have hset :
      {M : Multiset (ℕ × List ℕ) | M.Nodup ∧ (∀ x ∈ M, 0 < x.1 ∧ (∀ y ∈ x.2, 0 < y) ∧
        x.2.length ≤ 2 ∧ x.2.sum = x.1) ∧ (M.map Prod.fst).sum = 2} =
      {{(2, [2])}, {(2, [1, 1])}} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hnd, hM, hsum⟩
      have hcard : M.card = 1 := by
        induction M using Multiset.induction_on with
        | empty => simp at hsum
        | cons x M' _ =>
          induction M' using Multiset.induction_on with
          | empty => simp
          | cons y M'' _ =>
            have hx1 : 0 < x.1 := (hM x (Multiset.mem_cons_self ..)).1
            have hy1 : 0 < y.1 := (hM y (Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..))).1
            simp only [Multiset.map_cons, Multiset.sum_cons] at hsum
            have hxy1 : x.1 = 1 ∧ y.1 = 1 := by omega
            have hcomp1 : ∀ c : List ℕ, (∀ z ∈ c, 0 < z) → c.sum = 1 → c = [1] := by
              intro c hpos hcs
              cases c with
              | nil => simp at hcs
              | cons a t =>
                have ha : 0 < a := hpos a (List.mem_cons_self ..)
                cases t with
                | nil => simp at hcs; simp [hcs]
                | cons b u =>
                  have hb : 0 < b := hpos b (List.mem_cons_of_mem a (List.mem_cons_self ..))
                  simp at hcs; omega
            have hxs := hcomp1 x.2 (hM x (Multiset.mem_cons_self ..)).2.1
              ((hM x (Multiset.mem_cons_self ..)).2.2.2.trans hxy1.1)
            have hys := hcomp1 y.2
              (hM y (Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..))).2.1
              ((hM y (Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..))).2.2.2.trans hxy1.2)
            have hxeq : x = y := Prod.ext (by omega) (by rw [hxs, hys])
            exact False.elim ((Multiset.nodup_cons.mp hnd).1 (hxeq ▸ Multiset.mem_cons_self ..))
      obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hcard
      simp only [Multiset.map_singleton, Multiset.sum_singleton] at hsum
      obtain ⟨_, hpos, _, hxs⟩ := hM x (Multiset.mem_singleton_self x)
      rw [hsum] at hxs
      rcases hc : x.2 with _ | ⟨a, _ | ⟨b, _ | ⟨d, t⟩⟩⟩
      · simp [hc] at hxs
      · simp [hc] at hxs
        left; rw [show x = (2, [2]) from Prod.ext hsum (by rw [hc, hxs])]
      · have ha : 0 < a := hpos a (hc ▸ List.mem_cons_self ..)
        have hb : 0 < b := hpos b (hc ▸ List.mem_cons_of_mem a (List.mem_cons_self ..))
        simp [hc] at hxs
        have hab : a = 1 ∧ b = 1 := by omega
        right; rw [show x = (2, [1, 1]) from Prod.ext hsum (by rw [hc, hab.1, hab.2])]
      · have ha : 0 < a := hpos a (hc ▸ List.mem_cons_self ..)
        have hb : 0 < b := hpos b (hc ▸ List.mem_cons_of_mem a (List.mem_cons_self ..))
        have hd : 0 < d :=
          hpos d (hc ▸ List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_self ..)))
        simp [hc] at hxs; omega
    · rintro (rfl | rfl)
      · refine ⟨by decide, fun x hx => ?_, by decide⟩
        rw [Multiset.mem_singleton.mp hx]
        exact ⟨by decide, fun y hy => by simp at hy; omega, by decide, rfl⟩
      · refine ⟨by decide, fun x hx => ?_, by decide⟩
        rw [Multiset.mem_singleton.mp hx]
        exact ⟨by decide, fun y hy => by simp at hy; omega, by decide, rfl⟩
  rw [hset, Set.ncard_pair (by decide)]

-- Positive nonzero test for `coloredPartitions_differentParts_eq_restrictedColors` at `n = 2`:
-- Both restricted-color counts equal 2 (matching `{(2, 1)}` and `{(2, 2)}`).
example :
    {M : Multiset (ℕ × ℕ) | (∀ x ∈ M, 1 ≤ x.2 ∧ x.2 ≤ x.1 ∧ (Even x.1 → ¬ Even x.2)) ∧
        (M.map Prod.fst).sum = 2}.ncard = 2 ∧
    {M : Multiset (ℕ × ℕ) | (∀ x ∈ M, 1 ≤ x.2 ∧ x.2 ≤ x.1 ∧ (Even x.1 → Even x.2)) ∧
        (M.map Prod.fst).sum = 2}.ncard = 2 := by
  obtain ⟨h1, h2⟩ := coloredPartitions_differentParts_eq_restrictedColors 2
  rw [← h1, ← h2]
  have hset :
      {M : Multiset (ℕ × ℕ) | M.Nodup ∧ (∀ x ∈ M, 1 ≤ x.2 ∧ x.2 ≤ x.1) ∧
        (M.map Prod.fst).sum = 2} = {{(2, 1)}, {(2, 2)}} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hnd, hM, hsum⟩
      have hcard : M.card = 1 := by
        induction M using Multiset.induction_on with
        | empty => simp at hsum
        | cons x M' _ =>
          induction M' using Multiset.induction_on with
          | empty => simp
          | cons y M'' _ =>
            have hxM := hM x (Multiset.mem_cons_self ..)
            have hyM := hM y (Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..))
            simp only [Multiset.map_cons, Multiset.sum_cons] at hsum
            have hxeq : x = y := Prod.ext (by omega) (by omega)
            exact False.elim ((Multiset.nodup_cons.mp hnd).1 (hxeq ▸ Multiset.mem_cons_self ..))
      obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hcard
      simp only [Multiset.map_singleton, Multiset.sum_singleton] at hsum
      have hxM := hM x (Multiset.mem_singleton_self x)
      have hx2 : x.2 = 1 ∨ x.2 = 2 := by omega
      rcases hx2 with hx2 | hx2
      · left; rw [show x = (2, 1) from Prod.ext hsum hx2]
      · right; rw [show x = (2, 2) from Prod.ext hsum hx2]
    · rintro (rfl | rfl)
      · refine ⟨by decide, fun x hx => ?_, by decide⟩
        rw [Multiset.mem_singleton.mp hx]; omega
      · refine ⟨by decide, fun x hx => ?_, by decide⟩
        rw [Multiset.mem_singleton.mp hx]; omega
  rw [hset, Set.ncard_pair (by decide)]
  exact ⟨rfl, rfl⟩

-- Negative boundary test 1: omitting `hdouble` in `generalized_euler_partition_theorem`
-- (while `hS` and `hhalf` still hold) causes the equality to fail at `n = 2`.
-- Take `S = {[1]}`: LHS is empty (`ncard = 0`) while RHS contains `{(1, [1]), (1, [1])}`
-- (`ncard = 1`).
example :
    let S : Set (List ℕ) := {[1]}
    (∀ c ∈ S, ∀ x ∈ c, 0 < x) ∧
    (∀ c ∈ S, (∀ x ∈ c, Even x) → c.map (· / 2) ∈ S) ∧
    {M : Multiset (ℕ × List ℕ) | M.Nodup ∧ (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum = x.1) ∧
        (M.map Prod.fst).sum = 2}.ncard ≠
      {M : Multiset (ℕ × List ℕ) | (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum = x.1 ∧
        (Even x.1 → ¬ ∀ y ∈ x.2, Even y)) ∧ (M.map Prod.fst).sum = 2}.ncard := by
  intro S
  refine ⟨fun c hc x hx => by simp [S] at hc; subst hc; simp at hx; omega, ?_, ?_⟩
  · intro c hc hev
    simp [S] at hc
    subst hc
    have : Even 1 := hev 1 (List.mem_cons_self ..)
    obtain ⟨k, hk⟩ := this
    omega
  · have hlhs :
        {M : Multiset (ℕ × List ℕ) | M.Nodup ∧ (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum = x.1) ∧
          (M.map Prod.fst).sum = 2} = ∅ := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hnd, hM, hsum⟩
      have hcard : M.card ≤ 1 := by
        induction M using Multiset.induction_on with
        | empty => simp
        | cons x M' _ =>
          induction M' using Multiset.induction_on with
          | empty => simp
          | cons y M'' _ =>
            obtain ⟨_, hxS, hxs⟩ := hM x (Multiset.mem_cons_self ..)
            obtain ⟨_, hyS, hys⟩ := hM y (Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..))
            simp [S] at hxS hyS
            have hxeq : x = y := Prod.ext (by rw [← hxs, ← hys, hxS, hyS]) (by rw [hxS, hyS])
            exact False.elim ((Multiset.nodup_cons.mp hnd).1 (hxeq ▸ Multiset.mem_cons_self ..))
      have hsum_le : (M.map Prod.fst).sum ≤ 1 := by
        induction M using Multiset.induction_on with
        | empty => simp
        | cons x M' _ =>
          have hM' : M' = 0 := by
            simp only [Multiset.card_cons] at hcard
            exact Multiset.card_eq_zero.mp (by omega)
          subst hM'
          obtain ⟨_, hxS, hxs⟩ := hM x (Multiset.mem_cons_self ..)
          simp [S] at hxS
          simp [← hxs, hxS]
      omega
    have hrhs :
        {M : Multiset (ℕ × List ℕ) | (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum = x.1 ∧
          (Even x.1 → ¬ ∀ y ∈ x.2, Even y)) ∧ (M.map Prod.fst).sum = 2} =
        {{(1, [1]), (1, [1])}} := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hM, hsum⟩
        have hall : ∀ x ∈ M, x = (1, [1]) := by
          intro x hx
          obtain ⟨_, hxS, hxs, _⟩ := hM x hx
          simp [S] at hxS
          exact Prod.ext (by rw [← hxs, hxS]; rfl) hxS
        have hrepl : M = Multiset.replicate M.card (1, [1]) :=
          Multiset.eq_replicate.mpr ⟨rfl, hall⟩
        have hcard : M.card = 2 := by
          rw [hrepl] at hsum
          simpa using hsum
        rw [hrepl, hcard]
        rfl
      · rintro rfl
        refine ⟨fun x hx => ?_, by decide⟩
        change x ∈ (1, [1]) ::ₘ {(1, [1])} at hx
        simp only [Multiset.mem_cons, Multiset.mem_singleton, or_self] at hx
        subst hx
        exact ⟨by decide, rfl, rfl, fun ⟨k, hk⟩ => by omega⟩
    rw [hlhs, hrhs, Set.ncard_empty, Set.ncard_singleton]
    decide

-- Negative boundary test 2: omitting `hhalf` in `generalized_euler_partition_theorem`
-- (while `hS` and `hdouble` still hold) causes the equality to fail at `n = 2`.
-- Take `S = {c | ∃ k, c = [2 ^ (k + 1)]}`: LHS contains `{(2, [2])}` (`ncard = 1`) while
-- RHS is empty (`ncard = 0`).
example :
    let S : Set (List ℕ) := {c | ∃ k : ℕ, c = [2 ^ (k + 1)]}
    (∀ c ∈ S, ∀ x ∈ c, 0 < x) ∧
    (∀ c ∈ S, c.map (2 * ·) ∈ S) ∧
    {M : Multiset (ℕ × List ℕ) | M.Nodup ∧ (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum = x.1) ∧
        (M.map Prod.fst).sum = 2}.ncard ≠
      {M : Multiset (ℕ × List ℕ) | (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum = x.1 ∧
        (Even x.1 → ¬ ∀ y ∈ x.2, Even y)) ∧ (M.map Prod.fst).sum = 2}.ncard := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · rintro c ⟨k, rfl⟩ x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact Nat.two_pow_pos (k + 1)
  · rintro c ⟨k, rfl⟩
    refine ⟨k + 1, ?_⟩
    simp [pow_succ, mul_comm]
  · have hlhs :
        {M : Multiset (ℕ × List ℕ) | M.Nodup ∧ (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum = x.1) ∧
          (M.map Prod.fst).sum = 2} = {{(2, [2])}} := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hM, hsum⟩
        have hge2 : ∀ x ∈ M, 2 ≤ x.1 := by
          intro x hx
          obtain ⟨_, ⟨k, hk⟩, hxs⟩ := hM x hx
          rw [← hxs, hk]
          simp only [List.sum_cons, List.sum_nil, add_zero]
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [pow_succ]
          omega
        induction M using Multiset.induction_on with
        | empty => simp at hsum
        | cons x M' _ =>
          induction M' using Multiset.induction_on with
          | empty =>
            simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
              Multiset.sum_zero, add_zero] at hsum
            obtain ⟨_, ⟨k, hk⟩, hxs⟩ := hM x (Multiset.mem_cons_self ..)
            rw [hsum, hk] at hxs
            simp only [List.sum_cons, List.sum_nil, add_zero] at hxs
            have hk0 : k = 0 := by
              cases k with
              | zero => rfl
              | succ k =>
                have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
                rw [pow_succ, pow_succ] at hxs
                omega
            subst hk0
            rw [show x = (2, [2]) from Prod.ext hsum hk]
            rfl
          | cons y M'' _ =>
            have hx2 := hge2 x (Multiset.mem_cons_self ..)
            have hy2 := hge2 y (Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..))
            simp only [Multiset.map_cons, Multiset.sum_cons] at hsum
            omega
      · rintro rfl
        refine ⟨by decide, fun x hx => ?_, by decide⟩
        rw [Multiset.mem_singleton.mp hx]
        exact ⟨by decide, ⟨0, rfl⟩, rfl⟩
    have hrhs :
        {M : Multiset (ℕ × List ℕ) | (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum = x.1 ∧
          (Even x.1 → ¬ ∀ y ∈ x.2, Even y)) ∧ (M.map Prod.fst).sum = 2} = ∅ := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hM, hsum⟩
      induction M using Multiset.induction_on with
      | empty => simp at hsum
      | cons x M' _ =>
        obtain ⟨_, ⟨k, hk⟩, hxs, hne⟩ := hM x (Multiset.mem_cons_self ..)
        have hev1 : Even x.1 := by
          rw [← hxs, hk]
          simp only [List.sum_cons, List.sum_nil, add_zero, pow_succ]
          exact ⟨2 ^ k, by omega⟩
        have hev2 : ∀ y ∈ x.2, Even y := by
          intro y hy
          rw [hk, List.mem_singleton] at hy
          subst hy
          exact ⟨2 ^ k, by rw [pow_succ]; omega⟩
        exact hne hev1 hev2
    rw [hlhs, hrhs, Set.ncard_singleton, Set.ncard_empty]
    decide

end MetaMathlibExt.ColoredPartitionsEulerTypeCompleteTest
