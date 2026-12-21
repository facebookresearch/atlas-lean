/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Welfare of blockwise recombinations of two perfect assignments -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BlockSpliceWelfare

open Finset

/-- **Independent block recombination.** Two perfect assignments $f,g$ pair buyers with
items from their own block. On a specified set of blocks use $g$ and on every other block
use $f$. The resulting assignment is again a bijection between buyers and items. The
partition need not be the finest common partition, and the two assignments may coincide
on some or all blocks.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 17.1.1, p. 299, optimizes over perfect
matchings. This blockwise recombination is defined here. -/
def splice {I J K : Type*} [DecidableEq K] (α : I → K) (β : J → K) (f g : I ≃ J)
    (hf : ∀ i, β (f i) = α i) (hg : ∀ i, β (g i) = α i) (S : Finset K) : I ≃ J where
  toFun i := if α i ∈ S then g i else f i
  invFun j := if β j ∈ S then g.symm j else f.symm j
  left_inv i := by by_cases h : α i ∈ S <;> simp [h, hf, hg]
  right_inv j := by
    have u : α (f.symm j)=β j := by simpa using (hf (f.symm j)).symm
    have v : α (g.symm j)=β j := by simpa using (hg (g.symm j)).symm
    by_cases h : β j ∈ S <;> simp [h, u, v]

/-- **Sharp welfare extrema among blockwise exchanges.** On finite buyer and block sets,
let $d_k$ be the total gain in block $k$ from using $g$ instead of $f$. Welfare of a hybrid
is the welfare of $f$ plus the sum of the selected gains. Over all block choices the least
and greatest gains are the sums of the negative and positive parts, with the negative parts
retaining their signs. Both extrema are attained, and their sum equals the sum of the two
original welfare levels. Negative values and zero-gain blocks are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 17.1.1, p. 299, concerns assignment
weights. The exact attainable extrema for these recombinations are proved here. -/
theorem extrema {I J K : Type*} [Fintype I] [Fintype K] [DecidableEq K] (V : I → J → ℝ)
    (α : I → K) (β : J → K) (f g : I ≃ J) (hf : ∀ i, β (f i) = α i) (hg : ∀ i, β (g i) = α i) :
    let W := fun e : I ≃ J => ∑ i, V i (e i); let F := fun S => W (splice α β f g hf hg S)
    let d := fun k => ∑ i ∈ univ.filter (fun i => α i=k), (V i (g i) - V i (f i))
    (∀ S, F S = W f+∑ k ∈ S, d k) ∧ IsLeast (Set.range F) (W f+∑ k, min 0 (d k)) ∧
      IsGreatest (Set.range F) (W f+∑ k, max 0 (d k)) ∧
      (W f+∑ k, min 0 (d k)) + (W f+∑ k, max 0 (d k)) = W f + W g := by
  intro W F d
  have id (S : Finset K) : F S = W f+∑ k ∈ S, d k := by
    have delta (i : I) : V i (splice α β f g hf hg S i) - V i (f i) =
        if α i ∈ S then V i (g i) - V i (f i) else 0 := by by_cases h : α i ∈ S <;> simp [splice, h]
    rw [add_comm]; apply sub_eq_iff_eq_add.mp; dsimp [F, W]; rw [← sum_sub_distrib]; simp_rw [delta]
    let K := univ.filter (fun i => α i ∈ S)
    have eq (k) (hk : k ∈ S) : K.filter (fun i => α i=k) = univ.filter (fun i => α i=k) := by
      ext i; simp [K]; grind
    have split := sum_fiberwise_of_maps_to (s := K) (t := S) (g := α)
      (fun i hi => (mem_filter.mp hi).2) (fun i => V i (g i) - V i (f i))
    rw [← sum_filter]; change (∑ i ∈ K, _) = _; rw [← split]
    apply sum_congr rfl; intro k hk; dsimp [d]; rw [eq k hk]
  have rep (S : Finset K) : (∑ k ∈ S, d k) = ∑ k, if k ∈ S then d k else 0 := by
    rw [← sum_filter]; simp
  have bound (S : Finset K) (k : K) : min 0 (d k) ≤ (if k ∈ S then d k else 0) ∧
      (if k ∈ S then d k else 0) ≤ max 0 (d k) := by split_ifs <;> simp
  refine ⟨id,⟨⟨univ.filter (fun k => d k < 0), ?_⟩, ?_⟩,
    ⟨⟨univ.filter (fun k => 0 ≤ d k), ?_⟩, ?_⟩, ?_⟩
  · rw [id, rep]; congr 1; apply sum_congr rfl; intro k _; simp [min_def]; split_ifs <;> linarith
  · rintro _ ⟨S, rfl⟩; rw [id, rep]; exact add_le_add_right (sum_le_sum fun k _ => (bound S k).1) _
  · rw [id, rep]; congr 1; apply sum_congr rfl; intro k _; simp [max_def]
  · rintro _ ⟨S, rfl⟩; rw [id, rep]; exact add_le_add_right (sum_le_sum fun k _ => (bound S k).2) _
  · have sum : (∑ k, d k) = W g - W f := by
      dsimp [d, W]; rw [sum_fiberwise, sum_sub_distrib]
    have pair : (∑ k, min 0 (d k)) + (∑ k, max 0 (d k)) = ∑ k, d k := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro k _; rw [min_add_max, zero_add]
    linarith

/-- **Welfare guarantee for near-optimal matchings.** Suppose every perfect matching has
welfare at most $U$, and the two given matchings have welfare at least $U-e$ and $U-h$.
Then every blockwise recombination has welfare at least $U-e-h$. In particular two exact
optima allow arbitrary common-block exchanges while retaining optimality.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 17.1.1, p. 299, gives a dual bound on
matching weights. Exercise 17.1, p. 310, of the same edition shows that every perfect matching
inside the union of all maximum weight matchings is itself one, which gives the exact-optima
case. This two-deficit guarantee is proved here. -/
theorem near {I J K : Type*} [Fintype I] [DecidableEq K] (V : I → J → ℝ) (α : I → K) (β : J → K)
    (f g : I ≃ J) (hf : ∀ i, β (f i) = α i) (hg : ∀ i, β (g i) = α i) (S : Finset K) (U e h : ℝ) :
    let W := fun p : I ≃ J => ∑ i, V i (p i)
    (∀ p, W p ≤ U) → U - e ≤ W f → U - h ≤ W g → U - e - h ≤ W (splice α β f g hf hg S) := by
  classical
  intro W cap fOK gOK; let T := univ.image α \ S
  have pair : W (splice α β f g hf hg S) + W (splice α β f g hf hg T) = W f + W g := by
    dsimp [W]; rw [← sum_add_distrib,← sum_add_distrib]; apply sum_congr rfl; intro i _
    by_cases hi : α i ∈ S <;> simp [splice, T, hi, add_comm]
  linarith [cap (splice α β f g hf hg T)]

end MathlibExt.GameTheory.BlockSpliceWelfare
