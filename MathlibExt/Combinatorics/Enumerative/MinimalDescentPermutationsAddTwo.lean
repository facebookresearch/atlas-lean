/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.MinimalDescentPermutationsBasis
public import MathlibExt.Combinatorics.Enumerative.MinimalPermutationsEnumeration

/-!
# Minimal permutations with `d` descents of size `d + 2`

* `natCard_isMinimalWithDescents_add_two`: there are `2 ^ (d + 2) - (d + 1) (d + 2) - 2` minimal
  permutations with `d` descents of size `d + 2`, which is `minimal_permutations_card` read for
  `IsMinimalWithDescents` (`isMinimalWithDescents_iff_card`).
* `card_nonInterval`: `Fin m` has `2 ^ m - m (m + 1) / 2 - 1` nonempty subsets that are not
  intervals, so for `m = d + 1` half as many.

Source: M. Bouvel and E. Pergola, *Posets and permutations in the duplication-loss model:
minimal permutations with d descents*, Theoretical Computer Science 411 (2010), 2487–2501,
Theorem 6 and Proposition 4, numbered as in arXiv:0806.1494v1.
-/

@[expose] public section

namespace MetaMathlibExt

/-! ### Deletions as `minimal_permutations_card` writes them -/

section Deletions

variable {α : Type*} [LinearOrder α]

omit [LinearOrder α] in
private theorem eraseIdx_ofFn {m : ℕ} (f : Fin (m + 1) → α) (j : Fin (m + 1)) :
    (List.ofFn f).eraseIdx j = List.ofFn fun i => f (j.succAbove i) := by
  apply List.ext_getElem
  · have := j.isLt
    simp [List.length_eraseIdx]
    omega
  · intro i h1 h2
    rw [List.getElem_eraseIdx]
    simp only [List.getElem_ofFn]
    split_ifs with h
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simpa using h)]
      rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]
      rfl

private theorem card_filter_castSucc_succ {m : ℕ} (g : Fin (m + 1) → α) :
    (Finset.univ.filter fun i : Fin m => g i.castSucc > g i.succ).card =
      listDescents (List.ofFn g) := by
  rw [← card_descents_eq_listDescents]
  apply Finset.card_nbij (fun i : Fin m => i.castSucc)
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨by simp, hi⟩
  · intro a _ b _ h
    exact Fin.castSucc_injective _ h
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨h, hlt⟩ := hi
    refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
    exact hlt

end Deletions

-- Minimality, as `minimal_permutations_card` states it for permutations of `Fin (d + 2)`: `d`
-- descents, and fewer after deleting any one entry.
theorem isMinimalWithDescents_iff_card {d : ℕ} (σ : Equiv.Perm (Fin (d + 2))) :
    IsMinimalWithDescents d σ ↔
      ((Finset.univ.filter fun i : Fin (d + 1) => σ i.castSucc > σ i.succ).card = d ∧
        ∀ j : Fin (d + 2), (Finset.univ.filter fun i : Fin d =>
          σ (j.succAbove i.castSucc) > σ (j.succAbove i.succ)).card < d) := by
  rw [isMinimalWithDescents_iff_eraseIdx, card_filter_castSucc_succ]
  refine and_congr_right fun _ => ⟨fun h j => ?_, fun h j hj => ?_⟩
  · have key := card_filter_castSucc_succ fun i => σ (j.succAbove i)
    rw [key, ← eraseIdx_ofFn]
    exact h j j.isLt
  · have key := card_filter_castSucc_succ fun i => σ ((⟨j, hj⟩ : Fin (d + 2)).succAbove i)
    have := h ⟨j, hj⟩
    rw [key, ← eraseIdx_ofFn] at this
    exact this

private theorem add_mul_add_add_two_le_two_pow (d : ℕ) : (d + 1) * (d + 2) + 2 ≤ 2 ^ (d + 2) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ]
    have e1 : (d + 1 + 1) * (d + 1 + 2) + 2 = d * d + 5 * d + 8 := by ring
    have e2 : (d + 1) * (d + 2) + 2 = d * d + 3 * d + 4 := by ring
    rw [e1]
    rw [e2] at ih
    omega

-- Minimal permutations with `d` descents of size `d + 2` (the source's Theorem 6): there are
-- `2 ^ (d + 2) - (d + 1) (d + 2) - 2` of them.
theorem natCard_isMinimalWithDescents_add_two (d : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin (d + 2)) // IsMinimalWithDescents d σ} + (d + 1) * (d + 2) +
      2 = 2 ^ (d + 2) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.filter_congr fun σ _ => isMinimalWithDescents_iff_card σ, minimal_permutations_card]
  have := add_mul_add_add_two_le_two_pow d
  omega

/-! ### Non-interval subsets -/

section NonInterval

variable {m : ℕ}

-- `s` is a non-interval subset of `Fin m`: nonempty, and not of the form `Finset.Icc a b`.
def IsNonInterval (s : Finset (Fin m)) : Prop := s.Nonempty ∧ ∀ a b, s ≠ Finset.Icc a b

instance : DecidablePred (IsNonInterval (m := m)) := fun s => by
  unfold IsNonInterval
  infer_instance

private theorem card_filter_le_pairs (m : ℕ) :
    (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≤ p.2).card * 2 = m * (m + 1) := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have h1 : ∀ b : Fin m, (∑ a : Fin m, if a ≤ b then 1 else 0) = b.val + 1 := by
    intro b
    rw [← Finset.card_filter, Finset.filter_ge_eq_Iic, Fin.card_Iic]
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) m, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul, mul_one, add_mul, Finset.sum_range_id_mul_two]
  rcases m with _ | m
  · rfl
  · simp only [Nat.add_sub_cancel]
    ring

private theorem not_isNonInterval_iff (s : Finset (Fin m)) :
    ¬ IsNonInterval s ↔ s ∈ insert ∅ ((Finset.univ.filter fun p : Fin m × Fin m => p.1 ≤ p.2).image
      fun p => Finset.Icc p.1 p.2) := by
  simp only [IsNonInterval, not_and, not_forall, not_not, Finset.mem_insert, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · intro h
    rcases s.eq_empty_or_nonempty with hs | hs
    · exact Or.inl hs
    · obtain ⟨a, b, rfl⟩ := h hs
      exact Or.inr ⟨a, b, Finset.nonempty_Icc.1 hs, rfl⟩
  · rintro (rfl | ⟨a, b, -, rfl⟩) hs
    · exact absurd hs (by simp)
    · exact ⟨a, b, rfl⟩

-- Non-interval subsets (the source's Proposition 4): `Fin m` has `2 ^ m - m (m + 1) / 2 - 1`
-- nonempty subsets that are not intervals.
theorem card_nonInterval (m : ℕ) :
    (Finset.univ.filter fun s : Finset (Fin m) => IsNonInterval s).card * 2 + m * (m + 1) + 2 =
      2 ^ (m + 1) := by
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun s : Finset (Fin m) => IsNonInterval s)
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at htot
  have hnot : (Finset.univ.filter fun s : Finset (Fin m) => ¬ IsNonInterval s) =
      insert ∅ ((Finset.univ.filter fun p : Fin m × Fin m => p.1 ≤ p.2).image
        fun p => Finset.Icc p.1 p.2) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_isNonInterval_iff]
  have hnotmem : (∅ : Finset (Fin m)) ∉ (Finset.univ.filter fun p : Fin m × Fin m =>
      p.1 ≤ p.2).image fun p => Finset.Icc p.1 p.2 := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
      not_exists, not_and]
    intro a b hab h
    have := Finset.nonempty_Icc.2 hab
    rw [h] at this
    simp at this
  have hinj : Set.InjOn (fun p : Fin m × Fin m => Finset.Icc p.1 p.2)
      (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≤ p.2 : Finset (Fin m × Fin m)) := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hab hab' h
    have h1 : a ∈ Finset.Icc a' b' := h ▸ Finset.mem_Icc.2 ⟨le_rfl, hab⟩
    have h2 : a' ∈ Finset.Icc a b := h.symm ▸ Finset.mem_Icc.2 ⟨le_rfl, hab'⟩
    have h3 : b ∈ Finset.Icc a' b' := h ▸ Finset.mem_Icc.2 ⟨hab, le_rfl⟩
    have h4 : b' ∈ Finset.Icc a b := h.symm ▸ Finset.mem_Icc.2 ⟨hab', le_rfl⟩
    simp only [Finset.mem_Icc] at h1 h2 h3 h4
    exact Prod.ext (le_antisymm h2.1 h1.1) (le_antisymm h3.2 h4.2)
  rw [hnot, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj] at htot
  have := card_filter_le_pairs m
  rw [pow_succ]
  omega

end NonInterval

end MetaMathlibExt
