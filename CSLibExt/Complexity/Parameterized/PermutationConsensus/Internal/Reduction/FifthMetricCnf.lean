/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.FourMetricCnf
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.BreakpointLadder

/-! # Closest permutation for the ordered framed breakpoint distance is NP-hard from CNF-SAT

The rows are the ladder words of the cube vertices of `HammingCnf.hamRows`, with radius twice the
(even) Hamming radius.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open HammingCnf Ladder

variable {n : ℕ}

lemma length_filter_range_eq_card (L : ℕ) (p : ℕ → Bool) :
    ((List.range L).filter p).length = ((Finset.range L).filter fun i => p i = true).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]

lemma hamL_ofFn {L : ℕ} (a b : Fin L → Bool) : hamL (List.ofFn a) (List.ofFn b) = cubeDist a b := by
  unfold hamL cubeDist
  rw [List.length_ofFn, length_filter_range_eq_card]
  have : ((Finset.range L).filter fun i =>
      decide ((List.ofFn a).getD i false ≠ (List.ofFn b).getD i false) = true) =
      (Finset.univ.filter fun j : Fin L => a j ≠ b j).map ⟨Fin.val, Fin.val_injective⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, Finset.mem_map,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hi, hne⟩
      refine ⟨⟨i, hi⟩, ?_, rfl⟩
      simpa [List.getD_eq_getElem?_getD, hi] using hne
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j.isLt, ?_⟩
      simpa [List.getD_eq_getElem?_getD] using hj
  rw [this, Finset.card_map]

/-- The ladder rows of a CNF. -/
def ladderRows (n : ℕ) (φ : List (Cl n)) : List (List ℕ) :=
  (hamRows n φ).map fun v => ladderWord (List.ofFn (toCube v))

/-- **Closest permutation is NP-hard for the ordered framed breakpoint distance.** -/
theorem accepts_ladderRows_iff_sat (φ : List (Cl n)) :
    accepts .breakpoint .closest none (ladderRows n φ, 2 * (2 * n + 2)) = true ↔
      ∃ a : Fin n → Bool, ∀ cl ∈ φ, ∃ j, cl j = some (a j) := by
  rw [← hamRows_closest_iff]
  obtain ⟨tl, htl⟩ : ∃ tl, hamRows n φ = zeroV n :: tl := ⟨_, rfl⟩
  have hrows : ladderRows n φ =
      ((List.ofFn (toCube (zeroV n)) :: tl.map fun v => List.ofFn (toCube v)).map ladderWord) := by
    simp [ladderRows, htl, List.map_map, Function.comp_def]
  have hlen : ∀ τ ∈ List.ofFn (toCube (zeroV n)) :: tl.map fun v => List.ofFn (toCube v),
      τ.length = cubeLen n := by
    intro τ hτ
    rcases List.mem_cons.mp hτ with rfl | h
    · exact List.length_ofFn
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
      exact List.length_ofFn
  rw [hrows, accepts_ladderRows_iff (cubeLen n) (2 * n + 2) ⟨n + 1, by ring⟩ _ _ hlen, htl]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨c, hc⟩ := toCube_surjective (fun j : Fin (cubeLen n) => t.getD j false)
    have htc : t = List.ofFn (toCube c) := by
      rw [hc]
      apply List.ext_getElem
      · rw [List.length_ofFn, ht]
      · intro i h1 h2
        rw [List.getElem_ofFn]
        simp [List.getD_eq_getElem?_getD, h1]
    refine ⟨c, fun r hr => ?_⟩
    have hr' : List.ofFn (toCube r) ∈
        List.ofFn (toCube (zeroV n)) :: tl.map fun v => List.ofFn (toCube v) := by
      rcases List.mem_cons.mp hr with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, h, rfl⟩)
    have := h _ hr'
    rw [htc, hamL_ofFn, ← hdist_eq_cubeDist] at this
    exact this
  · rintro ⟨c, hc⟩
    refine ⟨List.ofFn (toCube c), List.length_ofFn, fun τ hτ => ?_⟩
    rcases List.mem_cons.mp hτ with rfl | h
    · rw [hamL_ofFn, ← hdist_eq_cubeDist]
      exact hc _ List.mem_cons_self
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      rw [hamL_ofFn, ← hdist_eq_cubeDist]
      exact hc _ (List.mem_cons_of_mem _ hv)

end Cslib.Complexity.PermutationConsensus.ClosestSearch
