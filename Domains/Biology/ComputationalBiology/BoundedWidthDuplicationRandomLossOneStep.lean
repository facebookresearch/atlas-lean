/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.OneDescentPermutations
public import Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLossModel
import Mathlib.Tactic.IntervalCases

/-!
# One duplication–loss step of bounded width

Following M. Bouvel and D. Rossin, Theoretical Computer Science 410 (2009) (arXiv:0801.2524),
Sections 2.1 and 2.2, this file reads the whole-genome results of
`WholeGenomeDuplicationRandomLoss` for steps of unbounded width, and proves that for finite
`K ≥ 1` a permutation is obtainable from the identity in at most one step of width at most `K` if
and only if it avoids `321`, `3142`, `2143` and the `2 ^ (K - 1)` permutations of `K + 1` entries
with one descent that neither start with their smallest entry nor end with their largest.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLoss

open MetaMathlibExt MetaMathlibExt.MinimalDescentPermutations
open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)
open Domains.Biology.ComputationalBiology.WholeGenomeDuplicationRandomLoss

/-! ### Unbounded width -/

theorem widthObtainable_top_iff_permDescents {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    WidthObtainable ⊤ n k (List.ofFn σ) ↔ permDescents σ + 1 ≤ 2 ^ k := by
  rw [widthObtainable_top_iff, obtainable_iff]

theorem isLeast_widthObtainable_top {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsLeast {k | WidthObtainable ⊤ n k (List.ofFn σ)} (Nat.clog 2 (permDescents σ + 1)) := by
  simp only [widthObtainable_top_iff_permDescents]
  exact ⟨Nat.le_pow_clog (by decide) _, fun k hk => (Nat.clog_le_iff_le_pow (by decide)).2 hk⟩

theorem exists_widthObtainable_top_iff_avoids {n : ℕ} (p : ℕ) (σ : Equiv.Perm (Fin n)) :
    (∃ k ≤ p, WidthObtainable ⊤ n k (List.ofFn σ)) ↔
      ∀ (m : ℕ) (β : Equiv.Perm (Fin m)), IsMinimalWithDescents (2 ^ p) β →
        ¬ HasPattern σ β := by
  simp only [widthObtainable_top_iff]
  exact exists_obtainable_iff_avoids p σ

theorem isMinimalWithDescents_iff_widthObtainable_top {m : ℕ} (p : ℕ) (β : Equiv.Perm (Fin m)) :
    IsMinimalWithDescents (2 ^ p) β ↔ ¬ (∃ k ≤ p, WidthObtainable ⊤ m k (List.ofFn β)) ∧
      ∀ (j : ℕ) (π : Equiv.Perm (Fin j)), j < m → HasPattern β π →
        ∃ k ≤ p, WidthObtainable ⊤ j k (List.ofFn π) := by
  simp only [widthObtainable_top_iff]
  exact isMinimalWithDescents_iff_not_obtainable p β

theorem not_exists_widthObtainable_one_of_two_le {K : ℕ∞} {m : ℕ} {β : Equiv.Perm (Fin m)}
    (h : 2 ≤ permDescents β) : ¬ ∃ k ≤ 1, WidthObtainable K m k (List.ofFn β) := by
  rintro ⟨k, hk, ho⟩
  have := (obtainable_iff β).1 ho.obtainable
  have : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hk
  omega

/-! ### One step -/

-- The permutations of `K + 1` entries with one descent that neither start with `0` nor end with
-- `K` are not obtainable in at most one step of width at most `K` (the source's Proposition 8).
theorem not_exists_widthObtainable_one_of_excluded {K : ℕ} {δ : Equiv.Perm (Fin (K + 1))}
    (h0 : δ 0 ≠ 0) (hl : δ (Fin.last K) ≠ Fin.last K) :
    ¬ ∃ k ≤ 1, WidthObtainable K (K + 1) k (List.ofFn δ) := by
  rintro ⟨k, hk, ho⟩
  have hhead : (List.ofFn δ).head? = some (δ 0) := by simp [List.ofFn_succ]
  have hlast : (List.ofFn δ).getLast? = some (δ (Fin.last K)) := by
    rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_append]
    simp
  have fhead : (List.finRange (K + 1)).head? = some 0 := by simp [List.finRange_succ]
  have flast : (List.finRange (K + 1)).getLast? = some (Fin.last K) := by
    rw [List.finRange_succ_last, List.getLast?_append]
    simp
  interval_cases k
  · have h : List.finRange (K + 1) = List.ofFn δ := ho
    rw [← h, fhead] at hhead
    exact h0 (Option.some.inj hhead).symm
  · obtain ⟨m, hm, A, W, B, keep, hg, hw, hh⟩ := ho
    have hm' : List.finRange (K + 1) = m := hm
    subst hm'
    have hw' : W.length ≤ K := by exact_mod_cast hw
    have hlen := congrArg List.length hg
    simp only [List.length_finRange, List.length_append] at hlen
    cases A with
    | cons a A =>
      rw [hg] at fhead
      rw [hh] at hhead
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at fhead hhead
      exact h0 (hhead.symm.trans fhead)
    | nil =>
      have hB : B ≠ [] := by
        rintro rfl
        simp at hlen
        omega
      have hb := List.getLast?_eq_some_getLast hB
      rw [hg] at flast
      rw [hh] at hlast
      simp only [List.nil_append, List.getLast?_append, hb, Option.some_or,
        Option.some.injEq] at flast hlast
      exact hl (hlast.symm.trans flast)

-- A split of the identity that keeps every gene below `l` in the first part and moves every gene
-- above `r` to the second part is one step of width at most `r + 1 - l`.
theorem isWindowStep_splitList {n : ℕ} (keep : Fin n → Bool) (l r : ℕ)
    (hlo : ∀ x : Fin n, (x : ℕ) < l → keep x = true)
    (hhi : ∀ x : Fin n, r < (x : ℕ) → keep x = false) :
    IsWindowStep ((r + 1 - l : ℕ) : ℕ∞) (List.finRange n) (splitList n keep) := by
  set L := List.finRange n
  set A := L.take l
  set W := (L.drop l).take (r + 1 - l)
  set B := (L.drop l).drop (r + 1 - l)
  have hL : L = A ++ W ++ B := by simp [A, W, B]
  have hA : ∀ x ∈ A, keep x = true := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    apply hlo
    simp only [A, List.getElem_take, L, List.getElem_finRange, Fin.val_cast]
    simp only [A, List.length_take] at hi
    omega
  have hB : ∀ x ∈ B, keep x = false := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    apply hhi
    simp only [B, List.getElem_drop, L, List.getElem_finRange, Fin.val_cast]
    omega
  refine ⟨A, W, B, keep, hL, ?_, ?_⟩
  · exact_mod_cast List.length_take_le _ _
  · simp only [splitList]
    rw [show List.finRange n = A ++ W ++ B from hL]
    have a1 : A.filter keep = A := List.filter_eq_self.2 hA
    have a2 : A.filter (fun x => !keep x) = [] :=
      List.filter_eq_nil_iff.2 fun x hx => by simp [hA x hx]
    have b1 : B.filter keep = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [hB x hx]
    have b2 : B.filter (fun x => !keep x) = B :=
      List.filter_eq_self.2 fun x hx => by simp [hB x hx]
    simp only [List.filter_append, a1, a2, b1, b2, List.append_nil, List.nil_append,
      List.append_assoc]

-- A permutation with at most one descent is obtainable in at most one step of width at most `K`,
-- or contains a permutation of `K + 1` entries with one descent that neither starts with `0` nor
-- ends with `K`.
theorem exists_widthObtainable_one_or_hasPattern {K : ℕ} (hK : 1 ≤ K) {n : ℕ}
    {σ : Equiv.Perm (Fin n)} (h : permDescents σ ≤ 1) :
    (∃ k ≤ 1, WidthObtainable K n k (List.ofFn σ)) ∨
      ∃ δ : Equiv.Perm (Fin (K + 1)), permDescents δ = 1 ∧ δ 0 ≠ 0 ∧
        δ (Fin.last K) ≠ Fin.last K ∧ HasPattern σ δ := by
  classical
  obtain ⟨keep, hσ⟩ := exists_keep_of_permDescents_le_one h
  by_cases hinv : ∃ x y : Fin n, keep x = false ∧ keep y = true ∧ x < y
  · obtain ⟨x0, y0, hx0, hy0, hxy⟩ := hinv
    set l := (Finset.univ.filter fun x => keep x = false).min' ⟨x0, by simp [hx0]⟩ with hldef
    set r := (Finset.univ.filter fun y => keep y = true).max' ⟨y0, by simp [hy0]⟩ with hrdef
    have hl : keep l = false := by
      have := Finset.min'_mem (Finset.univ.filter fun x => keep x = false) ⟨x0, by simp [hx0]⟩
      rw [← hldef] at this
      exact (Finset.mem_filter.1 this).2
    have hr : keep r = true := by
      have := Finset.max'_mem (Finset.univ.filter fun y => keep y = true) ⟨y0, by simp [hy0]⟩
      rw [← hrdef] at this
      exact (Finset.mem_filter.1 this).2
    have hlx : l ≤ x0 := Finset.min'_le _ _ (by simp [hx0])
    have hyr : y0 ≤ r := Finset.le_max' _ _ (by simp [hy0])
    have hlo : ∀ x : Fin n, (x : ℕ) < l → keep x = true := by
      intro x hx
      by_contra hc
      have := Finset.min'_le (Finset.univ.filter fun x => keep x = false) x (by simpa using hc)
      exact absurd (Fin.lt_def.2 hx) (not_lt.2 this)
    have hhi : ∀ x : Fin n, (r : ℕ) < x → keep x = false := by
      intro x hx
      by_contra hc
      have := Finset.le_max' (Finset.univ.filter fun y => keep y = true) x (by simpa using hc)
      exact absurd (Fin.lt_def.2 hx) (not_lt.2 this)
    have hlr : (l : ℕ) < r := by
      have h1 := Fin.lt_def.1 hxy
      have h2 := Fin.le_def.1 hlx
      have h3 := Fin.le_def.1 hyr
      omega
    by_cases hw : (r : ℕ) + 1 - l ≤ K
    · left
      refine ⟨1, le_rfl, ?_⟩
      rw [WidthObtainable, hσ]
      exact reach_one ((isWindowStep_splitList keep l r hlo hhi).mono (by exact_mod_cast hw))
    · right
      have hlK : (l : ℕ) + K ≤ r := by omega
      let f : Fin (K + 1) → Fin n := fun i =>
        if hi : (i : ℕ) < K then ⟨l + i, by have := r.isLt; omega⟩ else r
      have hf : StrictMono f := by
        intro i j hij
        have hij' := Fin.lt_def.1 hij
        have hj := j.isLt
        simp only [f]
        split_ifs with hi hj'
        · exact Fin.lt_def.2 (by simp only; omega)
        · exact Fin.lt_def.2 (by simp only; omega)
        · omega
        · omega
      have hf0 : f 0 = l := by
        simp only [f]
        split_ifs with h0
        · exact Fin.ext (by simp)
        · simp only [Fin.val_zero] at h0
          omega
      have hfK : f (Fin.last K) = r := by simp [f]
      set keep' : Fin (K + 1) → Bool := fun i => keep (f i)
      have hk0 : keep' 0 = false := by simp [keep', hf0, hl]
      have hkK : keep' (Fin.last K) = true := by simp [keep', hfK, hr]
      obtain ⟨hd, h0, hK'⟩ := splitPerm_oneDescent_ends_moved hk0 hkK
      refine ⟨splitPerm (K + 1) keep', hd, h0, hK', hasPattern_of_filter_eq_map hf ?_⟩
      rw [hσ, ofFn_splitPerm, splitList, splitList, List.filter_append, List.map_append,
        List.filter_filter, List.filter_filter]
      have e1 : (List.finRange n).filter (fun x => decide (x ∈ Set.range f) && keep x) =
          ((List.finRange n).filter fun x => decide (x ∈ Set.range f)).filter keep := by
        rw [List.filter_filter]
        exact List.filter_congr fun x _ => Bool.and_comm _ _
      have e2 : (List.finRange n).filter (fun x => decide (x ∈ Set.range f) && !keep x) =
          ((List.finRange n).filter fun x => decide (x ∈ Set.range f)).filter
            (fun x => !keep x) := by
        rw [List.filter_filter]
        exact List.filter_congr fun x _ => Bool.and_comm _ _
      rw [e1, e2, filter_mem_range_finRange f hf, List.filter_map, List.filter_map]
      rfl
  · left
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [WidthObtainable, hσ]
    refine (eq_finRange_of_isChain (splitList_perm keep) ?_).symm
    rw [List.isChain_iff_pairwise]
    refine List.pairwise_append.2 ⟨((List.pairwise_lt_finRange n).filter _).imp le_of_lt,
      ((List.pairwise_lt_finRange n).filter _).imp le_of_lt, fun a ha b hb => ?_⟩
    rw [List.mem_filter] at ha hb
    by_contra hab
    exact hinv ⟨b, a, by simpa using hb.2, ha.2, lt_of_not_ge hab⟩

-- The page's one-step theorem (the source's Theorem 9), for finite `K ≥ 1`.
theorem exists_widthObtainable_one_iff {K : ℕ} (hK : 1 ≤ K) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∃ k ≤ 1, WidthObtainable K n k (List.ofFn σ)) ↔
      ¬ HasPattern σ perm321 ∧ ¬ HasPattern σ perm3142 ∧ ¬ HasPattern σ perm2143 ∧
        ∀ δ : Equiv.Perm (Fin (K + 1)), permDescents δ = 1 → δ 0 ≠ 0 →
          δ (Fin.last K) ≠ Fin.last K → ¬ HasPattern σ δ := by
  constructor
  · intro hσ
    refine ⟨fun h => not_exists_widthObtainable_one_of_two_le permDescents_perm321.ge
        (exists_widthObtainable_of_hasPattern hσ h),
      fun h => not_exists_widthObtainable_one_of_two_le permDescents_perm3142.ge
        (exists_widthObtainable_of_hasPattern hσ h),
      fun h => not_exists_widthObtainable_one_of_two_le permDescents_perm2143.ge
        (exists_widthObtainable_of_hasPattern hσ h),
      fun δ _ h0 hl h => not_exists_widthObtainable_one_of_excluded h0 hl
        (exists_widthObtainable_of_hasPattern hσ h)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hd : permDescents σ ≤ 1 := by
      by_contra hlt
      rcases hasPattern_of_two_le_permDescents (by omega : 2 ≤ permDescents σ) with h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
    rcases exists_widthObtainable_one_or_hasPattern hK hd with h | ⟨δ, hδ, h0, hl, hpat⟩
    · exact h
    · exact absurd hpat (h4 δ hδ h0 hl)

end Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLoss
