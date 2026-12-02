/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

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

open MetaMathlibExt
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

/-! ### Permutations from lists -/

-- The permutation of `Fin N` whose one-line notation is the list `l`.
noncomputable def permOfList {N : ℕ} (l : List (Fin N)) (hl : l.length = N) (hnd : l.Nodup) :
    Equiv.Perm (Fin N) :=
  Equiv.ofBijective (fun i => l.get (Fin.cast hl.symm i))
    (Finite.injective_iff_bijective.1 fun _ _ h =>
      Fin.cast_injective _ ((List.Nodup.get_inj_iff hnd).1 h))

theorem ofFn_permOfList {N : ℕ} (l : List (Fin N)) (hl : l.length = N) (hnd : l.Nodup) :
    List.ofFn (permOfList l hl hnd) = l := by
  refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
  simp [permOfList]

-- A filter of the one-line notation of `σ` that lists the range of a strictly increasing `f` as
-- `f` maps the one-line notation of `π` is an occurrence of `π` in `σ`.
theorem hasPattern_of_filter_eq_map {n m : ℕ} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin m)}
    {f : Fin m → Fin n} (hf : StrictMono f)
    (h : (List.ofFn σ).filter (fun x => decide (x ∈ Set.range f)) = (List.ofFn π).map f) :
    HasPattern σ π := by
  obtain ⟨e, he, hl⟩ := exists_strictMono_of_sublist_ofFn σ (List.filter_sublist (l := List.ofFn σ)
    (p := fun x => decide (x ∈ Set.range f)))
  have hlen : ((List.ofFn σ).filter (fun x => decide (x ∈ Set.range f))).length = m := by
    rw [h]; simp
  refine ⟨fun i => e (Fin.cast hlen.symm i), fun i j hij => he hij, fun i j => ?_⟩
  have key : ∀ i : Fin m, σ (e (Fin.cast hlen.symm i)) = f (π i) := by
    intro i
    have h1 := List.getElem_of_eq (hl.trans h) (i := i.val)
      (by rw [List.length_ofFn, hlen]; exact i.isLt)
    simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply] at h1
    exact h1
  rw [key, key, hf.lt_iff_lt]

/-! ### Two descents -/

-- The patterns `321`, `3142` and `2143`, with values from `0`.
def perm321 : Equiv.Perm (Fin 3) :=
  ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩

def perm3142 : Equiv.Perm (Fin 4) :=
  ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩

def perm2143 : Equiv.Perm (Fin 4) :=
  ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩

theorem permDescents_perm321 : permDescents perm321 = 2 := by decide

theorem permDescents_perm3142 : permDescents perm3142 = 2 := by decide

theorem permDescents_perm2143 : permDescents perm2143 = 2 := by decide

-- The minimal permutations with two descents are `321`, `3142` and `2143`.
theorem hasPattern_of_isMinimalWithDescents_two {m : ℕ} {β : Equiv.Perm (Fin m)}
    (hβ : IsMinimalWithDescents 2 β) :
    HasPattern β perm321 ∨ HasPattern β perm3142 ∨ HasPattern β perm2143 := by
  have hb := hβ.bounds (by norm_num)
  rw [isMinimalWithDescents_iff_eraseIdx] at hβ
  obtain ⟨h1, h2⟩ := hb
  interval_cases m
  · revert β
    decide +kernel
  · revert β
    decide +kernel

-- A permutation with at least two descents contains `321`, `3142` or `2143`.
theorem hasPattern_of_two_le_permDescents {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : 2 ≤ permDescents σ) :
    HasPattern σ perm321 ∨ HasPattern σ perm3142 ∨ HasPattern σ perm2143 := by
  obtain ⟨m, β, hβ, hσβ⟩ := exists_isMinimalWithDescents_hasPattern (d := 2) (by norm_num) σ h
  rcases hasPattern_of_isMinimalWithDescents_two hβ with h' | h' | h'
  · exact Or.inl (hasPattern_trans hσβ h')
  · exact Or.inr (Or.inl (hasPattern_trans hσβ h'))
  · exact Or.inr (Or.inr (hasPattern_trans hσβ h'))

theorem not_exists_widthObtainable_one_of_two_le {K : ℕ∞} {m : ℕ} {β : Equiv.Perm (Fin m)}
    (h : 2 ≤ permDescents β) : ¬ ∃ k ≤ 1, WidthObtainable K m k (List.ofFn β) := by
  rintro ⟨k, hk, ho⟩
  have := (obtainable_iff β).1 ho.obtainable
  have : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hk
  omega


/-! ### Splits of the identity -/

-- The one-line notation of one whole-genome step from the identity: the genes `x` with `keep x`,
-- in increasing order, then the other genes, in increasing order.
def splitList (N : ℕ) (keep : Fin N → Bool) : List (Fin N) :=
  (List.finRange N).filter keep ++ (List.finRange N).filter fun x => !keep x

theorem splitList_perm {N : ℕ} (keep : Fin N → Bool) :
    (splitList N keep).Perm (List.finRange N) :=
  List.filter_append_perm _ _

theorem splitList_nodup {N : ℕ} (keep : Fin N → Bool) : (splitList N keep).Nodup :=
  (splitList_perm keep).nodup_iff.2 (List.nodup_finRange N)

theorem length_splitList {N : ℕ} (keep : Fin N → Bool) : (splitList N keep).length = N := by
  rw [(splitList_perm keep).length_eq, List.length_finRange]

-- The permutation whose one-line notation is `splitList N keep`.
noncomputable def splitPerm (N : ℕ) (keep : Fin N → Bool) : Equiv.Perm (Fin N) :=
  permOfList (splitList N keep) (length_splitList keep) (splitList_nodup keep)

theorem ofFn_splitPerm {N : ℕ} (keep : Fin N → Bool) :
    List.ofFn (splitPerm N keep) = splitList N keep :=
  ofFn_permOfList _ _ _

-- A list of distinct genes that is sorted and lists every gene is the identity.
theorem eq_finRange_of_isChain {N : ℕ} {l : List (Fin N)} (hp : l.Perm (List.finRange N))
    (hc : l.IsChain (· ≤ ·)) : l = List.finRange N :=
  List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
    (List.isChain_iff_pairwise.1 hc) ((List.pairwise_lt_finRange N).imp le_of_lt) hp

theorem listDescents_filter_finRange {N : ℕ} (p : Fin N → Bool) :
    listDescents ((List.finRange N).filter p) = 0 :=
  (listDescents_eq_zero_iff _).2
    (((List.pairwise_lt_finRange N).filter p).isChain.imp fun _ _ h => h.le)

-- A split of the identity that moves `0` to the second part and the largest gene to the first part
-- has one descent and neither starts with `0` nor ends with the largest gene.
theorem splitPerm_mem {K : ℕ} {keep : Fin (K + 1) → Bool} (h0 : keep 0 = false)
    (hl : keep (Fin.last K) = true) :
    permDescents (splitPerm (K + 1) keep) = 1 ∧ splitPerm (K + 1) keep 0 ≠ 0 ∧
      splitPerm (K + 1) keep (Fin.last K) ≠ Fin.last K := by
  set F := (List.finRange (K + 1)).filter keep with hFdef
  set G := (List.finRange (K + 1)).filter (fun x => !keep x) with hGdef
  have hofFn : List.ofFn (splitPerm (K + 1) keep) = F ++ G := ofFn_splitPerm keep
  have hlen : F.length + G.length = K + 1 := by
    rw [← List.length_append, ← hofFn, List.length_ofFn]
  have hF : Fin.last K ∈ F := List.mem_filter.2 ⟨List.mem_finRange _, hl⟩
  have hG : (0 : Fin (K + 1)) ∈ G := List.mem_filter.2 ⟨List.mem_finRange _, by simp [h0]⟩
  have hFpos : 0 < F.length := List.length_pos_of_mem hF
  have hGpos : 0 < G.length := List.length_pos_of_mem hG
  have hfirst : splitPerm (K + 1) keep 0 ≠ 0 := by
    intro h
    have h1 : (List.ofFn (splitPerm (K + 1) keep))[0]'(by simp) = 0 := by simpa using h
    simp only [hofFn] at h1
    rw [List.getElem_append_left hFpos] at h1
    have hm := (List.mem_filter.1 (h1 ▸ List.getElem_mem hFpos)).2
    rw [h0] at hm
    exact absurd hm (by decide)
  have hlast : splitPerm (K + 1) keep (Fin.last K) ≠ Fin.last K := by
    intro h
    have h1 : (List.ofFn (splitPerm (K + 1) keep))[K]'(by simp) = Fin.last K := by
      rw [List.getElem_ofFn]
      exact h
    simp only [hofFn] at h1
    rw [List.getElem_append_right (by omega)] at h1
    have hm := (List.mem_filter.1 (h1 ▸ List.getElem_mem (l := G) (by omega))).2
    rw [hl] at hm
    exact absurd hm (by decide)
  refine ⟨?_, hfirst, hlast⟩
  rw [permDescents_eq_listDescents, hofFn, listDescents_append, listDescents_filter_finRange,
    listDescents_filter_finRange]
  have hle := descentIndicator_le_one F.getLast? G.head?
  have hne : descentIndicator F.getLast? G.head? ≠ 0 := by
    intro h0'
    have hz : listDescents (F ++ G) = 0 := by
      rw [listDescents_append, listDescents_filter_finRange, listDescents_filter_finRange, h0']
    have heq := eq_finRange_of_isChain (splitList_perm keep) ((listDescents_eq_zero_iff _).1 hz)
    apply hfirst
    have h1 : (List.ofFn (splitPerm (K + 1) keep))[0]'(by simp) =
        (List.finRange (K + 1))[0]'(by simp) := by
      simp only [hofFn]
      exact List.getElem_of_eq heq _
    simpa using h1
  omega

/-! ### One step -/

-- The permutations of `K + 1` entries with one descent that neither start with `0` nor end with
-- `K` are not obtainable in at most one step of width at most `K` (the source's Proposition 8).
theorem not_exists_widthObtainable_one_of_mem {K : ℕ} {δ : Equiv.Perm (Fin (K + 1))}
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


-- A permutation with at most one descent is one whole-genome step from the identity.
theorem exists_keep_of_permDescents_le_one {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : permDescents σ ≤ 1) : ∃ keep : Fin n → Bool, List.ofFn σ = splitList n keep := by
  obtain ⟨g, hg, keep, hk⟩ := (obtainable_iff (k := 1) σ).2 (by omega)
  have hg' : g = List.finRange n := hg
  subst hg'
  exact ⟨keep, hk⟩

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
      obtain ⟨hd, h0, hK'⟩ := splitPerm_mem hk0 hkK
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
      fun δ _ h0 hl h => not_exists_widthObtainable_one_of_mem h0 hl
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


/-! ### The number of excluded permutations of `K + 1` entries -/

-- In a split of the identity that moves `0` to the second part, the genes before `0` are the
-- kept ones.
theorem splitPerm_symm_lt_symm_zero_iff {K : ℕ} {keep : Fin (K + 1) → Bool} (h0 : keep 0 = false)
    (x : Fin (K + 1)) :
    (splitPerm (K + 1) keep).symm x < (splitPerm (K + 1) keep).symm 0 ↔ keep x = true := by
  set δ := splitPerm (K + 1) keep
  set F := (List.finRange (K + 1)).filter keep
  set G := (List.finRange (K + 1)).filter (fun x => !keep x)
  have hofFn : List.ofFn δ = F ++ G := ofFn_splitPerm keep
  have hlen : F.length + G.length = K + 1 := by
    rw [← List.length_append, ← hofFn, List.length_ofFn]
  have happ : ∀ (i : ℕ) (hi : i < K + 1),
      δ ⟨i, hi⟩ = (F ++ G)[i]'(by rw [List.length_append]; omega) := by
    intro i hi
    have := List.getElem_ofFn (f := δ) (i := i) (by simpa using hi)
    simp only [hofFn] at this
    exact this.symm
  have hG0 : G = 0 :: (List.map Fin.succ (List.finRange K)).filter (fun x => !keep x) := by
    simp only [G, List.finRange_succ, List.filter_cons, h0, Bool.not_false, ite_true]
  have hpos0 : (δ.symm 0 : ℕ) = F.length := by
    have hlt : F.length < K + 1 := by
      have : 0 < G.length := by rw [hG0]; simp
      omega
    have h1 : δ ⟨F.length, hlt⟩ = 0 := by
      rw [happ, List.getElem_append_right (le_refl _)]
      simp [hG0]
    rw [← h1, Equiv.symm_apply_apply]
  rw [Fin.lt_def, hpos0]
  constructor
  · intro hx
    by_contra hk
    have hxG : x ∈ G := List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hk⟩
    obtain ⟨j, hj, hGj⟩ := List.mem_iff_getElem.1 hxG
    have h1 : δ ⟨F.length + j, by omega⟩ = x := by
      rw [happ, List.getElem_append_right (by omega)]
      simpa using hGj
    rw [← h1, Equiv.symm_apply_apply] at hx
    simp at hx
  · intro hk
    have hxF : x ∈ F := List.mem_filter.2 ⟨List.mem_finRange _, hk⟩
    obtain ⟨j, hj, hFj⟩ := List.mem_iff_getElem.1 hxF
    have h1 : δ ⟨j, by omega⟩ = x := by
      rw [happ, List.getElem_append_left hj]
      exact hFj
    rw [← h1, Equiv.symm_apply_apply]
    exact hj

-- Every permutation of `D` is a split of the identity that moves `0` and keeps `K`.
theorem exists_keep_of_mem {K : ℕ} {δ : Equiv.Perm (Fin (K + 1))} (hd : permDescents δ = 1)
    (h0 : δ 0 ≠ 0) (hl : δ (Fin.last K) ≠ Fin.last K) :
    ∃ keep : Fin (K + 1) → Bool, keep 0 = false ∧ keep (Fin.last K) = true ∧
      δ = splitPerm (K + 1) keep := by
  obtain ⟨keep, hk⟩ := exists_keep_of_permDescents_le_one (σ := δ) (by omega)
  have hδ : δ = splitPerm (K + 1) keep :=
    Equiv.ext (congrFun (List.ofFn_injective (hk.trans (ofFn_splitPerm keep).symm)))
  refine ⟨keep, ?_, ?_, hδ⟩
  · by_contra hk0
    simp only [Bool.not_eq_false] at hk0
    apply h0
    have hhead : (List.ofFn δ).head? = some (δ 0) := by simp [List.ofFn_succ]
    rw [hk, splitList, List.finRange_succ, List.filter_cons, hk0] at hhead
    simpa using hhead.symm
  · by_contra hkK
    simp only [Bool.not_eq_true] at hkK
    apply hl
    have hlast : (List.ofFn δ).getLast? = some (δ (Fin.last K)) := by
      rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_append]
      simp
    rw [hk, splitList, List.getLast?_append, List.finRange_succ_last, List.filter_append] at hlast
    simp [hkK] at hlast
    exact hlast.symm

theorem card_filter_not_mem_zero_mem_last {K : ℕ} (hK : 1 ≤ K) :
    (Finset.univ.filter fun S : Finset (Fin (K + 1)) => 0 ∉ S ∧ Fin.last K ∈ S).card =
      2 ^ (K - 1) := by
  have hne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  set M := (Finset.univ.erase (0 : Fin (K + 1))).erase (Fin.last K)
  have hM : M.card = K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hM, ← Finset.card_powerset]
  refine Finset.card_bij' (fun S _ => S.erase (Fin.last K)) (fun T _ => insert (Fin.last K) T)
    ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    refine Finset.mem_powerset.2 fun x hx => ?_
    obtain ⟨hxl, hxS⟩ := Finset.mem_erase.1 hx
    exact Finset.mem_erase.2 ⟨hxl, Finset.mem_erase.2 ⟨fun h => hS.1 (h ▸ hxS), Finset.mem_univ _⟩⟩
  · intro T hT
    have hT' := Finset.mem_powerset.1 hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or,
      and_true]
    rintro (h | h)
    · exact hne h
    · exact (Finset.mem_erase.1 (Finset.mem_erase.1 (hT' h)).2).1 rfl
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.insert_erase hS.2
  · intro T hT
    have hT' := Finset.mem_powerset.1 hT
    exact Finset.erase_insert fun h => (Finset.mem_erase.1 (hT' h)).1 rfl

-- There are `2 ^ (K - 1)` permutations of `K + 1` entries with one descent that neither start with
-- `0` nor end with `K`.
theorem card_mem {K : ℕ} (hK : 1 ≤ K) :
    (Finset.univ.filter fun δ : Equiv.Perm (Fin (K + 1)) =>
      permDescents δ = 1 ∧ δ 0 ≠ 0 ∧ δ (Fin.last K) ≠ Fin.last K).card = 2 ^ (K - 1) := by
  classical
  rw [← card_filter_not_mem_zero_mem_last hK]
  refine Finset.card_bij' (fun δ _ => Finset.univ.filter fun x => δ.symm x < δ.symm 0)
    (fun S _ => splitPerm (K + 1) fun x => decide (x ∈ S)) ?_ ?_ ?_ ?_
  · intro δ hδ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
    obtain ⟨keep, hk0, hkK, rfl⟩ := exists_keep_of_mem hδ.1 hδ.2.1 hδ.2.2
    exact ⟨lt_irrefl _, (splitPerm_symm_lt_symm_zero_iff hk0 _).2 hkK⟩
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact splitPerm_mem (by simpa using hS.1) (by simpa using hS.2)
  · intro δ hδ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ
    obtain ⟨keep, hk0, hkK, rfl⟩ := exists_keep_of_mem hδ.1 hδ.2.1 hδ.2.2
    congr 1
    funext x
    simp [splitPerm_symm_lt_symm_zero_iff hk0]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    ext x
    simp [splitPerm_symm_lt_symm_zero_iff (keep := fun x => decide (x ∈ S)) (by simpa using hS.1)]

end Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLoss
