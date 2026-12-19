/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.WeakBicliqueSaturation

open SimpleGraph Finset

-- Eight edges of a 3-by-4 host. The last corner is blocked initially, but a
-- legal sequence fills all four missing entries. The lower bound is eight.
private abbrev seed : Finset (Fin 3 × Fin 4) :=
  {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 3), (2, 0), (2, 2)}
private abbrev s₁ := insert (0, 3) seed
private abbrev s₂ := insert (1, 2) s₁
private abbrev s₃ := insert (2, 1) s₂

private lemma seed_fills : IsWeaklyBisaturated 1 2 seed := by
  have h₁ : BicliqueStep 1 2 seed s₁ := ⟨0, 3,{1},{0, 1}, by decide +kernel⟩
  have h₂ : BicliqueStep 1 2 s₁ s₂ := ⟨1, 2,{0},{0, 1}, by decide +kernel⟩
  have h₃ : BicliqueStep 1 2 s₂ s₃ := ⟨2, 1,{0},{0, 2}, by decide +kernel⟩
  have h₄ : BicliqueStep 1 2 s₃ univ := ⟨2, 3,{0},{0, 1}, by decide +kernel⟩
  exact (((Relation.ReflTransGen.single h₁).tail h₂).tail h₃).tail h₄

example : IsWeaklyBisaturated 1 2 seed ∧ seed.card = 8 ∧
    ¬BicliqueStep 1 2 seed (insert (2, 3) seed) ∧ ¬IsWeaklyBisaturated 2 1 seed := by
  refine ⟨seed_fills, by decide, ?_, fun reverse => ?_⟩
  · rintro ⟨i, j, A, B, miss, eq, _, _, ha, hb, left, right, rect⟩
    have pair : (i, j) = ((2, 3) : Fin 3 × Fin 4) := (mem_insert.mp
      (eq ▸ mem_insert_self (i, j) seed : (i, j) ∈ insert (2, 3) seed)).resolve_right miss
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    obtain ⟨x, rfl⟩ := card_eq_one.mp ha
    have one := (by decide : ∀ x, (x, 3) ∈ seed → x = 1) x (left _ (mem_singleton_self _))
    subst x
    have sub : B ⊆ ({0} : Finset (Fin 4)) := fun y hy => mem_singleton.mpr <|
      (by decide : ∀ y, (2, y) ∈ seed → (1, y) ∈ seed → y = 0) _ (right _ hy)
        (rect _ (mem_singleton_self _) _ hy)
    have := card_le_card sub; simp [hb] at this
  · have bound := (weaklyBisaturated_sizes (Fin 3) (Fin 4) 2 1 8).mp ⟨seed, reverse, by decide⟩
    exact (by decide : ¬(3*4 - (3-2)*(4-1) ≤ 8)) bound.1

-- The class order matters: in the same 3-by-4 host the labeled K₃,₂ needs nine edges,
-- so no eight-edge set is weakly bisaturated for it, unlike the K₂,₃ seed above.
example : ¬∃ E : Finset (Fin 3 × Fin 4), IsWeaklyBisaturated 2 1 E ∧ E.card = 8 :=
  fun h => absurd ((weaklyBisaturated_sizes _ _ _ _ _).mp h) (by decide)

-- More edges than the minimum need not suffice: the disjoint union of two
-- complete 2-by-2 blocks has eight edges, yet admits no first K₂, ₂ completion.
private abbrev blocks : Finset (Fin 4 × Fin 4) := univ.filter fun e => e.1.val / 2 = e.2.val / 2

example : blocks.card = 8 ∧ ¬IsWeaklyBisaturated 1 1 blocks ∧
    ∃ E : Finset (Fin 4 × Fin 4), IsWeaklyBisaturated 1 1 E ∧ E.card = 7 := by
  refine ⟨by decide +kernel, ?_, (weaklyBisaturated_sizes (Fin 4) (Fin 4) 1 1 7).mpr (by decide)⟩
  have blocked (F : Finset (Fin 4 × Fin 4)) : ¬BicliqueStep 1 1 blocks F := by
    rintro ⟨i, j, A, B, miss, _, hi, hj, ha, hb, left, right, rect⟩
    obtain ⟨x, rfl⟩ := card_eq_one.mp ha; obtain ⟨y, rfl⟩ := card_eq_one.mp hb
    have a := left x (mem_singleton_self _); have b := right y (mem_singleton_self _)
    have c := rect x (mem_singleton_self _) y (mem_singleton_self _)
    simp [blocks] at a b c miss; exact miss (b.trans (c.symm.trans a))
  intro h
  have same {F} (chain : Relation.ReflTransGen (BicliqueStep 1 1) blocks F) : F = blocks := by
    induction chain with
    | refl => rfl
    | tail _ step ih => exact False.elim (blocked _ (ih ▸ step))
  exact (by decide +kernel : (univ : Finset (Fin 4 × Fin 4)) ≠ blocks) (same h)

-- A singleton target row can grow without any second row; a too-large target
-- column class cannot fit at all. An empty class is also covered by the formula.
example : (∃ E : Finset (Fin 3 × Fin 4), IsWeaklyBisaturated 0 2 E ∧ E.card = 6) ∧
    (∀ E : Finset (Fin 3 × Fin 4), IsWeaklyBisaturated 1 4 E ↔ E = univ) ∧
    (∃ E : Finset (Fin 0 × Fin 4), IsWeaklyBisaturated 2 1 E ∧ E.card = 0) :=
  ⟨(weaklyBisaturated_sizes _ _ _ _ _).mpr (by decide),
    fun _ => weaklyBisaturated_iff_full_of_small (.inr (by decide)),
    (weaklyBisaturated_sizes _ _ _ _ _).mpr (by decide)⟩
