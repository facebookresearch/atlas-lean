/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeightedSchreier
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Fin
import MathlibExt.Combinatorics.Enumerative.WeightedSchreierSplit

/-!
# Weighted Schreier counts for small offsets

If `k ≥ l + 2`, an admissible subset omitting `k` in `[1,k+l]` can also be counted with
`k` inserted. Closing the gap at `k` does not change admissibility: a member below the gap
is unchanged, and a set with all members above the gap has at most `l` members.

## References

* Hùng Việt Chu and Zachary Louis Vasseur, *Weighted Schreier-type Sets and the
  Fibonacci Sequence*, The Fibonacci Quarterly 62 (2024), no. 4, pp. 305–315,
  Theorem 1.4 (p. 307; proof p. 313) and Proposition 3.5 (pp. 311–312).
  https://www.mathstat.dal.ca/FQ/Papers/62-4/chu08302024rev.pdf
* Hùng Việt Chu, *The Fibonacci Sequence and Schreier-Zeckendorf Sets*, Journal of Integer
  Sequences 22 (2019), Article 19.6.5, pp. 1–12, Theorem 1 (the count `D_n` cited in
  Chu and Vasseur's proof of Proposition 3.5).
  https://cs.uwaterloo.ca/journals/JIS/VOL22/Chu2/chu9.html
-/

namespace MetaMathlibExt

open Finset

/-- **Weighted Schreier counts equal twice a Fibonacci number for small offsets.** Let
$a_{k,n}$ be the weighted Schreier count and let $F_n$ denote the Fibonacci numbers, with
$F_0 = 0$ and $F_1 = 1$. For all $k, \ell \ge 0$ with $k \ge \ell + 2$, we have
$a_{k,k+\ell} = 2F_{k+\ell}$.

Source: Hùng Việt Chu and Zachary Louis Vasseur, *Weighted Schreier-type Sets and the
Fibonacci Sequence*, The Fibonacci Quarterly 62 (2024), no. 4, Theorem 1.4
(`fq-2024-chu08302024rev-thm-1.4`). -/
public theorem weightedSchreierCount_add_of_le {k l : ℕ} (hkl : l + 2 ≤ k) :
    weightedSchreierCount k (k + l) = 2 * Nat.fib (k + l) := by
  let n := k + l - 1
  let G := ((Icc 1 (k + l)).erase k).powerset.filter fun E ↦ ∀ m ∈ E, E.card < m
  rw [weightedSchreierCount_eq_card_omit_add_card_insert (by omega) (by omega)]
  change G.card + (G.filter fun E ↦ E.card < k).card = _
  have hsize : ∀ E ∈ G, (E : Finset ℕ).card < k := by
    intro E hE
    obtain ⟨hsub, hlt⟩ := mem_filter.mp hE
    by_cases h : ∃ m ∈ E, m < k
    · obtain ⟨m, hm, hmk⟩ := h
      exact (hlt m hm).trans hmk
    · have htail : E ⊆ Ioc k (k + l) := by
        intro m hm
        obtain ⟨hne, hi⟩ := mem_erase.mp (mem_powerset.mp hsub hm)
        have hge : k ≤ m := Nat.le_of_not_lt fun hmk ↦ h ⟨m, hm, hmk⟩
        exact mem_Ioc.mpr ⟨by omega, (mem_Icc.mp hi).2⟩
      have hc := card_le_card htail
      rw [Nat.card_Ioc] at hc
      omega
  rw [filter_true_of_mem hsize]
  change G.card + G.card = _
  have hn : n + 1 = k + l := by dsimp [n]; omega
  let label (r : ℕ) : Fin r ↪ ℕ := Fin.valEmbedding.trans (addRightEmbedding 1)
  have hlabel {r : ℕ} (j : Fin r) : label r j = j.val + 1 := rfl
  let p : Fin (n + 1) := ⟨k - 1, by omega⟩
  let shift : Fin n ↪ ℕ := p.succAboveEmb.trans (label (n + 1))
  have hshift (j : Fin n) : shift j = if label n j < k then label n j else label n j + 1 := by
    change (p.succAbove j).val + 1 = _
    rw [hlabel]
    split
    · rename_i hj
      rw [Fin.succAbove_of_castSucc_lt p j (show j.val < k - 1 by omega)]
      rfl
    · rename_i hj
      rw [Fin.succAbove_of_le_castSucc p j (show k - 1 ≤ j.val by omega)]
      rfl
  have hshort : (univ : Finset (Fin n)).map (label n) = Icc 1 n := by
    ext m
    simp only [mem_map, mem_univ, true_and, mem_Icc, hlabel]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨by omega, j.isLt⟩
    · rintro ⟨hm, hmn⟩
      exact ⟨⟨m - 1, by omega⟩, by dsimp; omega⟩
  have hlong : (univ : Finset (Fin n)).map shift = (Icc 1 (k + l)).erase k := by
    apply eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨j, -, rfl⟩ := mem_map.mp hm
      apply mem_erase.mpr
      rw [mem_Icc, hshift, hlabel]
      have hj := j.isLt
      split <;> omega
    · rw [card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩), Nat.card_Icc,
        card_map, card_univ, Fintype.card_fin]
      dsimp [n]
      omega
  have hcount (f : Fin n ↪ ℕ) :
      (((univ : Finset (Fin n)).map f).powerset.filter fun E ↦ ∀ m ∈ E, E.card < m).card =
        ((univ : Finset (Fin n)).powerset.filter fun S ↦ ∀ j ∈ S, S.card < f j).card := by
    symm
    have hmem (S : Finset (Fin n)) :
        S.map f ∈ ((univ : Finset (Fin n)).map f).powerset.filter (fun E ↦ ∀ m ∈ E, E.card < m) ↔
          S ∈ (univ : Finset (Fin n)).powerset.filter (fun S ↦ ∀ j ∈ S, S.card < f j) := by
      simp only [mem_filter, mem_powerset, map_subset_map, card_map, forall_mem_map]
    apply card_bij (fun S _ ↦ S.map f)
    · exact fun S hS ↦ (hmem S).mpr hS
    · exact fun _ _ _ _ h ↦ map_injective f h
    · intro E hE
      obtain ⟨S, -, rfl⟩ := subset_map_iff.mp (mem_powerset.mp (mem_filter.mp hE).1)
      exact ⟨S, (hmem S).mp hE, rfl⟩
  have hcond (S : Finset (Fin n)) :
      (∀ j ∈ S, S.card < shift j) ↔ ∀ j ∈ S, S.card < label n j := by
    constructor
    · intro h
      have hG : S.map shift ∈ G := by
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr ?_, ?_⟩
        · rw [← hlong, map_subset_map]
          exact subset_univ _
        · simpa only [card_map, forall_mem_map] using h
      have hcard : S.card < k := by simpa only [card_map] using hsize (S.map shift) hG
      intro j hj
      by_cases hjk : label n j < k
      · simpa only [hshift, ite_eq_left hjk] using h j hj
      · exact hcard.trans_le (Nat.le_of_not_lt hjk)
    · intro h j hj
      have hlt := h j hj
      rw [hshift]
      split <;> omega
  have hgap : G.card = weightedSchreierCount (n + 1) n := by
    have hweight (E : Finset ℕ) (hE : E ∈ (Icc 1 n).powerset) : E.filter (· ≠ n + 1) = E := by
      rw [filter_ne', erase_eq_of_notMem]
      intro hc
      have := (mem_Icc.mp (mem_powerset.mp hE hc)).2
      omega
    rw [weightedSchreierCount, filter_congr (fun E hE ↦ by rw [hweight E hE])]
    change (((Icc 1 (k + l)).erase k).powerset.filter fun E ↦ ∀ m ∈ E, E.card < m).card = _
    rw [← hlong, ← hshort, hcount, hcount]
    exact congrArg Finset.card (filter_congr fun S _ ↦ hcond S)
  rw [hgap, weightedSchreierCount_of_lt (Nat.lt_succ_self n), hn, two_mul]

end MetaMathlibExt
