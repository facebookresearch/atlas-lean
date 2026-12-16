/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TreeShrink

/-! # Tests for the reasonable removing space of the k-shrink problem

* The distances between three leaves on a line, $\delta(i, j) = |i - j|$, are the leaf distances of
  a tree, and the three leaves form a singly paired set, so the results apply to them: its
  reasonable removing spaces $S_0, S_1, S_2$ have $1, 2, 3$ sets.
* On a singly paired set of four leaves, the reasonable removing spaces $S_0, \dots, S_3$ have
  $1, 2, 3, 4$ sets, $10$ in all.
* Every optimal removing set of one leaf of a singly paired set is a reasonable removal, and for a
  diameter pair $(a, b)$ some optimal removing set of two leaves contains $a$ or $b$.
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.TreeShrink

open Domains.Biology.Phylogenetics.TreeShrink MathlibExt.Biology.Phylogenetics.Buneman Finset

-- The distances between the leaves `0`, `1`, `2` of a line.
def lineDist (i j : Fin 3) : ℕ := max (i : ℕ) j - min (i : ℕ) j

theorem lineDist_fourPoint (x y z t : Fin 3) :
    lineDist x y + lineDist z t ≤
      max (lineDist x z + lineDist y t) (lineDist x t + lineDist y z) := by
  revert x y z t
  decide

-- The distances between three leaves on a line are the leaf distances of a tree.
theorem isTreeMetric_lineDist : IsTreeMetric fun i j : Fin 3 => (lineDist i j : ℝ) := by
  refine isTreeMetric_of_fourPointCondition _ (fun x => by simp [lineDist])
    (fun x y => by simp [lineDist, max_comm, min_comm]) fun x y z t => ?_
  exact_mod_cast lineDist_fourPoint x y z t

-- Removing a diameter leaf of the three leaves keeps the other diameter leaves on the diameter.
example {a : Fin 3} (ha : a ∈ diamSet (fun i j : Fin 3 => (lineDist i j : ℝ)) univ) :
    (diamSet (fun i j : Fin 3 => (lineDist i j : ℝ)) univ).erase a ⊆
      diamSet (fun i j : Fin 3 => (lineDist i j : ℝ)) (univ.erase a) :=
  diamSet_erase_subset isTreeMetric_lineDist (by simp) ha

-- The diameter of a set of the three leaves, computed with natural numbers.
def lineDiam (B : Finset (Fin 3)) : ℕ :=
  (insert 0 ((B ×ˢ B).image fun p => lineDist p.1 p.2)).max' (insert_nonempty _ _)

theorem diam_line (B : Finset (Fin 3)) :
    diam (fun i j : Fin 3 => (lineDist i j : ℝ)) B = lineDiam B := by
  unfold diam
  refine (isGreatest_max' _ _).unique ⟨?_, fun y hy => ?_⟩
  · have hm := max'_mem (insert 0 ((B ×ˢ B).image fun p => lineDist p.1 p.2))
      (insert_nonempty _ _)
    rcases mem_insert.1 hm with h | h
    · rw [lineDiam, h, Nat.cast_zero]
      exact mem_insert_self _ _
    · obtain ⟨p, hp, he⟩ := mem_image.1 h
      exact mem_insert_of_mem (mem_image.2 ⟨p, hp, by rw [lineDiam, ← he]⟩)
  · rcases mem_insert.1 hy with rfl | hy
    · exact Nat.cast_nonneg _
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
      have h : lineDist p.1 p.2 ≤ lineDiam B :=
        le_max' _ (lineDist p.1 p.2) (mem_insert_of_mem (mem_image.2 ⟨p, hp, rfl⟩))
      change (lineDist p.1 p.2 : ℝ) ≤ lineDiam B
      exact_mod_cast h

theorem card_linePairs : ∀ B : Finset (Fin 3), 2 ≤ #B →
    #(((B ×ˢ B).filter fun p => p.1 ≠ p.2 ∧ lineDist p.1 p.2 = lineDiam B).image
      fun p => s(p.1, p.2)) = 1 := by
  decide

-- The three leaves on a line form a singly paired set.
theorem isSinglyPaired_line : IsSinglyPaired (fun i j : Fin 3 => (lineDist i j : ℝ)) univ := by
  intro B _ hB
  unfold diamPairs
  simp only [diam_line, Nat.cast_inj]
  exact card_linePairs B hB

-- Its reasonable removing spaces `S_0`, `S_1`, `S_2` have `1`, `2`, `3` sets.
example :
    #(removingSpace (fun i j : Fin 3 => (lineDist i j : ℝ)) 2 univ) = 3 ∧
      ∑ i ∈ range (2 + 1), #(removingSpace (fun i j : Fin 3 => (lineDist i j : ℝ)) i univ) = 6 := by
  obtain ⟨h1, h2⟩ := card_removingSpace isTreeMetric_lineDist isSinglyPaired_line (k := 2) (by simp)
  exact ⟨h1, by omega⟩

-- On a singly paired set of four leaves, the removing spaces up to `S_3` have `1 + 2 + 3 + 4` sets.
example {L : Type*} [DecidableEq L] {δ : L → L → ℝ} (hδ : IsTreeMetric δ) {A : Finset L}
    (hs : IsSinglyPaired δ A) (hA : #A = 4) :
    #(removingSpace δ 3 A) = 4 ∧ ∑ i ∈ range (3 + 1), #(removingSpace δ i A) = 10 := by
  obtain ⟨h1, h2⟩ := card_removingSpace hδ hs (k := 3) (by omega)
  exact ⟨h1, by omega⟩

-- An optimal removing set of one leaf of a singly paired set is a reasonable removal.
example {L : Type*} [DecidableEq L] {δ : L → L → ℝ} (hδ : IsTreeMetric δ) {A R : Finset L}
    (hs : IsSinglyPaired δ A) (hA : 2 ≤ #A) (hR : IsOptimalRemoval δ A 1 R) :
    R ∈ removingSpace δ 1 A :=
  mem_removingSpace_of_isOptimalRemoval hδ 1 hs (by omega) hR

-- For a diameter pair `a`, `b`, some optimal removing set of two leaves is reasonable and contains
-- `a` or `b`.
example {L : Type*} [DecidableEq L] {δ : L → L → ℝ} (hδ : IsTreeMetric δ) {A : Finset L}
    (hA : 3 ≤ #A) {a b : L} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (habd : δ a b = diam δ A) :
    ∃ R ∈ removingSpace δ 2 A, (a ∈ R ∨ b ∈ R) ∧ IsOptimalRemoval δ A 2 R :=
  exists_mem_removingSpace_of_diam hδ (by norm_num) (by omega) ha hb hab habd

end DomainsTest.Biology.Phylogenetics.TreeShrink
