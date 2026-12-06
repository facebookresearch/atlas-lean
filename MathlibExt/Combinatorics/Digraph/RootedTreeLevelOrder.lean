/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Children of the first vertices of a rooted tree in level order

A rooted tree on the vertices `0, …, N - 1` is listed in level order when a generation that
increases by one along each arc is monotone along the listing: the root comes first, then the
vertices of the next generation in any order, and so on. Each vertex other than the root then
has its parent among the vertices listed before it, so the first `n` vertices have together at
least `n - 1` children, and exactly `n - 1` if and only if no vertex follows them. Read as an
outbreak started by one index case, with transmission chains fully reconstructed and cases
listed by generation, this bounds the mean offspring of the first `n` cases below by
`(n - 1) / n`.

## Main results

* `Digraph.IsRootedTree.sub_one_le_sum_card_children`: for a rooted tree on `N` vertices listed
  in level order and `1 ≤ n ≤ N`, the first `n` vertices have together at least `n - 1` children,
  so at least `(n - 1) / n` on average, and the sum equals `n - 1`, and the mean `(n - 1) / n`,
  if and only if `N = n`.

Source: J. O. Lloyd-Smith, Maximum likelihood estimation of the negative binomial dispersion
parameter for highly overdispersed data, with applications to infectious diseases, *PLoS ONE*
2(2) (2007) e180, §2.1.4 and Discussion, <https://doi.org/10.1371/journal.pone.0000180>.
-/

public section

open Finset

namespace Digraph.IsRootedTree

variable {N : ℕ} {G : Digraph (Fin N)} {r : Fin N} {gen : Fin N → ℕ}

/-- In a level order, every arc points forward in the listing. -/
private lemma lt_of_adj (hgen : ∀ ⦃u v⦄, G.Adj u v → gen v = gen u + 1) (hmono : Monotone gen)
    {u v : Fin N} (h : G.Adj u v) : u < v := by
  by_contra hle
  have h₁ := hmono (not_lt.mp hle)
  have h₂ := hgen h
  omega

/-- In a level order, the root is listed first. -/
private lemma val_root (hG : G.IsRootedTree r) (hgen : ∀ ⦃u v⦄, G.Adj u v → gen v = gen u + 1)
    (hmono : Monotone gen) : (r : ℕ) = 0 := by
  by_contra h0
  obtain ⟨u, hu, -⟩ := hG.2.2.1 ⟨0, by omega⟩ fun h ↦ h0 (by rw [← h])
  have := Fin.lt_def.mp (lt_of_adj hgen hmono hu)
  simp at this

/-- **Lower bound on the mean offspring of an outbreak dataset.** Let `G` be a rooted tree with
root `r` on the vertices `0, …, N - 1`, listed in order of a generation `gen` that increases by
one along each arc (`gen` is monotone, so the root comes first, then all vertices of the next
generation in any order, and so on). For `1 ≤ n ≤ N`, the first `n` vertices
`Fin.castLE hnN i`, `i : Fin n`, have together at least `n - 1` children, so their mean number
of children is at least `(n - 1) / n`; the sum equals `n - 1`, and the mean equals
`(n - 1) / n`, if and only if `N = n`.

For an outbreak started by a single index case `r`, with transmission chains fully reconstructed,
`G` has an arc from each case to each case it infected, `gen` is the generation of a case, and
`#{j | G.Adj i j}` is the number `x_i` of secondary cases infected by case `i`. So the first `n`
cases of an outbreak with at least `n` cases satisfy `∑ x_i ≥ n - 1` and
`(1 / n) ∑ x_i ≥ (n - 1) / n`, with equality if and only if the outbreak has exactly `n` cases
(Lloyd-Smith, *PLoS ONE* 2(2) (2007) e180, §2.1.4 and Discussion). -/
theorem sub_one_le_sum_card_children [DecidableRel G.Adj] (hG : G.IsRootedTree r)
    (hgen : ∀ ⦃u v⦄, G.Adj u v → gen v = gen u + 1) (hmono : Monotone gen) {n : ℕ}
    (hn : 1 ≤ n) (hnN : n ≤ N) :
    n - 1 ≤ ∑ i : Fin n, #{j | G.Adj (Fin.castLE hnN i) j} ∧
      ((n : ℝ) - 1) / n ≤ (∑ i : Fin n, (#{j | G.Adj (Fin.castLE hnN i) j} : ℝ)) / n ∧
      (∑ i : Fin n, #{j | G.Adj (Fin.castLE hnN i) j} = n - 1 ↔ N = n) ∧
      ((∑ i : Fin n, (#{j | G.Adj (Fin.castLE hnN i) j} : ℝ)) / n = ((n : ℝ) - 1) / n ↔
        N = n) := by
  -- The children of the first `n` vertices, counted once each.
  set D : Finset (Fin N) := univ.biUnion fun i : Fin n ↦ {j | G.Adj (Fin.castLE hnN i) j}
    with hD
  have hsum : ∑ i : Fin n, #{j | G.Adj (Fin.castLE hnN i) j} = #D := by
    refine (card_biUnion fun i _ i' _ hii' ↦ disjoint_left.mpr fun j hj hj' ↦ ?_).symm
    simp only [mem_filter, mem_univ, true_and] at hj hj'
    have hjr : j ≠ r := by
      rintro rfl
      exact hG.2.1 _ hj
    exact hii' (Fin.castLE_injective hnN ((hG.2.2.1 j hjr).unique hj hj'))
  -- Every vertex `1, …, m` with `m ≤ n` has its parent among the first `n` vertices.
  have hlow : ∀ m, m ≤ n → m < N → m ≤ #D := by
    intro m hmn hmN
    have hsub : Icc 1 m ⊆ D.map Fin.valEmbedding := by
      intro x hx
      rw [mem_Icc] at hx
      have hxN : x < N := by omega
      have hxr : (⟨x, hxN⟩ : Fin N) ≠ r := by
        intro h
        have := congrArg Fin.val h
        simp only [val_root hG hgen hmono] at this
        omega
      obtain ⟨u, hu, -⟩ := hG.2.2.1 _ hxr
      have hux := Fin.lt_def.mp (lt_of_adj hgen hmono hu)
      refine mem_map.mpr ⟨⟨x, hxN⟩, ?_, rfl⟩
      rw [hD, mem_biUnion]
      refine ⟨⟨u, by simp only at hux; omega⟩, mem_univ _, ?_⟩
      simpa using hu
    simpa using card_le_card hsub
  -- If no vertex follows the first `n`, the children are vertices other than the root.
  have hup : N = n → #D ≤ n - 1 := by
    intro h
    have hsub : D ⊆ univ.erase r := by
      intro j hj
      rw [hD, mem_biUnion] at hj
      obtain ⟨i, -, hij⟩ := hj
      simp only [mem_filter, mem_univ, true_and] at hij
      exact mem_erase.mpr ⟨by rintro rfl; exact hG.2.1 _ hij, mem_univ j⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin] at this
    omega
  have hle : n - 1 ≤ #D := hlow (n - 1) (by omega) (by omega)
  have hiff : #D = n - 1 ↔ N = n := by
    refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm (hup h) hle⟩
    by_contra hne
    have := hlow n le_rfl (by omega)
    omega
  have hcast : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Nat.cast_sum, hsum, hcast]
  refine ⟨hle, ?_, hiff, ?_⟩
  · gcongr
  · rw [div_left_inj₀ hn0.ne', Nat.cast_inj]
    exact hiff

end Digraph.IsRootedTree
