/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwo
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Factor complexity of the second meta-automatic sequence

This file proves the factor-complexity formula for the second meta-automatic sequence.
Length-fifteen factors determine their octal alignment. Counting the factors in each
alignment gives a recurrence, and a finite enumeration supplies the initial counts.
The recurrence is solved on dyadic intervals before separating the three logarithm residues.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Proposition 37 (`jis-2026-26.4.1-prop-37`).
-/

namespace MetaMathlibExt

private theorem block_formula (i : ℕ) :
    metaAutomaticTwo i = xor (metaAutomaticTwo (i / 8))
      ([false, true, true, false].getD (i % 4) false) := by
  obtain ⟨w, hw₀, hwstep, hwout⟩ := metaAutomaticTwo_morphism_coding
  let step (q d : ℕ) : ℕ :=
    ([[0, 1, 3, 2], [2, 3, 1, 0], [3, 2, 0, 1], [1, 0, 2, 3]].getD q []).getD d 0
  let bits : List Bool := [false, true, true, false]
  have hwbound (m : ℕ) : w m < 4 := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hm : m = 0
      · simp [hm, hw₀]
      have hq := ih (m / 4) (Nat.div_lt_self (by omega) (by decide))
      have hr : m % 4 < 4 := Nat.mod_lt _ (by decide)
      have he := hwstep (m / 4) (m % 4) hr
      rw [Nat.div_add_mod] at he
      interval_cases h : w (m / 4) <;> interval_cases h' : m % 4 <;> simp_all
  have h64 (n r : ℕ) (hr : r < 64) :
      metaAutomaticTwo (64 * n + r) = xor (metaAutomaticTwo n)
        (xor (bits.getD (r % 4) false) (bits.getD (r / 8 % 4) false)) := by
    have he : w (64 * n + r) =
        step (step (step (w n) (r / 16)) (r / 4 % 4)) (r % 4) := by
      rw [show 64 * n + r = 4 * (16 * n + r / 4) + r % 4 by omega,
        hwstep _ _ (by omega),
        show 16 * n + r / 4 = 4 * (4 * n + r / 16) + r / 4 % 4 by omega,
        hwstep _ _ (by omega), hwstep n (r / 16) (by omega)]
    have hc : ∀ (q : Fin 4) (s : Fin 64),
        decide (step (step (step q.val (s.val / 16)) (s.val / 4 % 4)) (s.val % 4) % 2 = 1) =
          xor (decide (q.val % 2 = 1))
            (xor (bits.getD (s.val % 4) false) (bits.getD (s.val / 8 % 4) false)) := by
      decide
    simpa only [hwout, he] using hc ⟨w n, hwbound n⟩ ⟨r, hr⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i = 0
    · simp [hi, metaAutomaticTwo]
    have h := h64 (i / 64) (i % 64) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at h
    have hlow : i % 64 % 4 = i % 4 := by omega
    have hhigh : i % 64 / 8 % 4 = i / 8 % 4 := by omega
    rw [hlow, hhigh] at h
    have hsmall := ih (i / 8) (Nat.div_lt_self (by omega) (by decide))
    rw [Nat.div_div_eq_div_mul] at hsmall
    rw [h, hsmall]
    change xor (metaAutomaticTwo (i / 64))
      (xor (bits.getD (i % 4) false) (bits.getD (i / 8 % 4) false)) =
        xor (xor (metaAutomaticTwo (i / 64)) (bits.getD (i / 8 % 4) false))
          (bits.getD (i % 4) false)
    cases metaAutomaticTwo (i / 64) <;> cases bits.getD (i % 4) false <;>
      cases bits.getD (i / 8 % 4) false <;> rfl

private theorem no_constant_triple (i : ℕ) :
    ¬ (metaAutomaticTwo i = metaAutomaticTwo (i + 1) ∧
      metaAutomaticTwo (i + 1) = metaAutomaticTwo (i + 2)) := by
  intro h
  obtain hi | hi : i % 2 = 0 ∨ i % 2 = 1 := by omega
  · have he : i = 2 * (i / 2) := by omega
    have hb := metaAutomaticTwo_balanced (i / 2)
    rw [← he, h.1] at hb
    cases hv : metaAutomaticTwo (i + 1) <;> rw [hv] at hb <;> contradiction
  · have he : i + 1 = 2 * ((i + 1) / 2) := by omega
    have hb := metaAutomaticTwo_balanced ((i + 1) / 2)
    rw [← he, h.2] at hb
    cases hv : metaAutomaticTwo (i + 2) <;> rw [hv] at hb <;> contradiction

private def shortBlock (r : Fin 8) (v : Fin 3 → Bool) : Fin 15 → Bool :=
  fun j => xor (v ⟨(r.val + j.val) / 8, by omega⟩)
    ([false, true, true, false].getD ((r.val + j.val) % 4) false)

private theorem shortBlock_alignment (r s : Fin 8) (u v : Fin 3 → Bool)
    (hu : ¬ (u 0 = u 1 ∧ u 1 = u 2))
    (hv : ¬ (v 0 = v 1 ∧ v 1 = v 2))
    (h : shortBlock r u = shortBlock s v) : r = s := by
  have check : ∀ (r s : Fin 8) (u v : Fin 3 → Bool),
      ¬ (u 0 = u 1 ∧ u 1 = u 2) → ¬ (v 0 = v 1 ∧ v 1 = v 2) →
      shortBlock r u = shortBlock s v → r = s := by decide
  exact check r s u v hu hv h

private theorem shortBlock_factor (n s : ℕ) (hn : 15 ≤ n) (j : Fin 15) :
    shortBlock ⟨s % 8, Nat.mod_lt _ (by decide)⟩
      (InfiniteWord.factor metaAutomaticTwo 3 (s / 8)) j =
      InfiniteWord.factor metaAutomaticTwo n s ⟨j.val, by omega⟩ := by
  simp only [shortBlock, InfiniteWord.factor_apply]
  rw [block_formula (s + j.val)]
  congr 1
  · congr 1
    omega
  · congr 1
    omega

private theorem factor_alignment (n s t : ℕ) (hn : 15 ≤ n)
    (h : InfiniteWord.factor metaAutomaticTwo n s =
      InfiniteWord.factor metaAutomaticTwo n t) : s % 8 = t % 8 := by
  let r : Fin 8 := ⟨s % 8, Nat.mod_lt _ (by decide)⟩
  let q : Fin 8 := ⟨t % 8, Nat.mod_lt _ (by decide)⟩
  have hu : ¬ (InfiniteWord.factor metaAutomaticTwo 3 (s / 8) 0 =
      InfiniteWord.factor metaAutomaticTwo 3 (s / 8) 1 ∧
      InfiniteWord.factor metaAutomaticTwo 3 (s / 8) 1 =
      InfiniteWord.factor metaAutomaticTwo 3 (s / 8) 2) := by
    simpa [InfiniteWord.factor_apply]
      using no_constant_triple (s / 8)
  have hv : ¬ (InfiniteWord.factor metaAutomaticTwo 3 (t / 8) 0 =
      InfiniteWord.factor metaAutomaticTwo 3 (t / 8) 1 ∧
      InfiniteWord.factor metaAutomaticTwo 3 (t / 8) 1 =
      InfiniteWord.factor metaAutomaticTwo 3 (t / 8) 2) := by
    simpa [InfiniteWord.factor_apply]
      using no_constant_triple (t / 8)
  have hs : shortBlock r (InfiniteWord.factor metaAutomaticTwo 3 (s / 8)) =
      shortBlock q (InfiniteWord.factor metaAutomaticTwo 3 (t / 8)) := by
    funext j
    rw [shortBlock_factor n s hn j, shortBlock_factor n t hn j]
    exact congrFun h ⟨j.val, by omega⟩
  exact congrArg Fin.val (shortBlock_alignment r q _ _ hu hv hs)

private def expandFactor (n : ℕ) (r : Fin 8)
    (u : Fin ((n + r.val + 7) / 8) → Bool) : Fin n → Bool :=
  fun j => xor (u ⟨(r.val + j.val) / 8, by omega⟩)
    ([false, true, true, false].getD ((r.val + j.val) % 4) false)

private theorem expandFactor_occurrence (n i : ℕ) (r : Fin 8) :
    expandFactor n r (InfiniteWord.factor metaAutomaticTwo ((n + r.val + 7) / 8) i) =
      InfiniteWord.factor metaAutomaticTwo n (8 * i + r.val) := by
  funext j
  simp only [expandFactor, InfiniteWord.factor_apply]
  rw [block_formula (8 * i + r.val + j.val)]
  congr 1
  · congr 1
    omega
  · congr 1
    omega

private theorem expandFactor_injective (n : ℕ) (r : Fin 8) (hn : 0 < n) :
    Function.Injective (expandFactor n r) := by
  intro u v h
  funext j
  let k := if j.val = 0 then 0 else 8 * j.val - r.val
  have hk : k < n := by dsimp [k]; split <;> omega
  have hj : (r.val + k) / 8 = j.val := by dsimp [k]; split <;> omega
  have he := congrFun h ⟨k, hk⟩
  simp only [expandFactor, hj] at he
  exact Bool.xor_left_inj.mp he

private theorem factor_count (n : ℕ) (hn : 15 ≤ n) :
    wordFactorComplexity metaAutomaticTwo n =
      ∑ r : Fin 8, wordFactorComplexity metaAutomaticTwo ((n + r.val + 7) / 8) := by
  classical
  let s (r : Fin 8) := expandFactor n r ''
    InfiniteWord.factorSet metaAutomaticTwo ((n + r.val + 7) / 8)
  have hs : (⋃ r, s r) = InfiniteWord.factorSet metaAutomaticTwo n := by
    ext v
    constructor
    · intro hv
      obtain ⟨r, u, hu, rfl⟩ := Set.mem_iUnion.mp hv
      obtain ⟨i, rfl⟩ := hu
      exact ⟨8 * i + r.val, (expandFactor_occurrence n i r).symm⟩
    · rintro ⟨i, rfl⟩
      let r : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
      apply Set.mem_iUnion.mpr
      refine ⟨r, InfiniteWord.factor metaAutomaticTwo ((n + r.val + 7) / 8) (i / 8),
        ⟨i / 8, rfl⟩, ?_⟩
      simpa only [r, Nat.div_add_mod] using expandFactor_occurrence n (i / 8) r
  have hd : Pairwise fun r q => Disjoint (s r) (s q) := by
    intro r q hrq
    apply Set.disjoint_left.mpr
    rintro v ⟨u, hu, hru⟩ ⟨w, hw, hqw⟩
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hw
    have he : InfiniteWord.factor metaAutomaticTwo n (8 * i + r.val) =
        InfiniteWord.factor metaAutomaticTwo n (8 * j + q.val) := by
      rw [← expandFactor_occurrence n i r, ← expandFactor_occurrence n j q]
      exact hru.trans hqw.symm
    have ha := factor_alignment n _ _ hn he
    apply hrq
    apply Fin.ext
    simpa [Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt q.isLt] using ha
  have hf (r : Fin 8) : (s r).Finite := Set.toFinite _
  calc
    wordFactorComplexity metaAutomaticTwo n = (⋃ r, s r).ncard := by
      rw [hs, wordFactorComplexity]
    _ = ∑ r : Fin 8, (s r).ncard := by
      simpa only [finsum_eq_sum_of_fintype] using Set.ncard_iUnion_of_finite hf hd
    _ = ∑ r : Fin 8, wordFactorComplexity metaAutomaticTwo ((n + r.val + 7) / 8) := by
      apply Finset.sum_congr rfl
      intro r _
      exact Set.ncard_image_of_injective _ (expandFactor_injective n r (by omega))

private theorem all_triples_occur : ∀ u : Fin 3 → Bool,
    ¬ (u 0 = u 1 ∧ u 1 = u 2) →
      ∃ i : Fin 14, InfiniteWord.factor metaAutomaticTwo 3 i.val = u := by
  have hc : ∀ u : Fin 3 → Bool, ¬ (u 0 = u 1 ∧ u 1 = u 2) →
      ∃ i : Fin 14, ∀ j : Fin 3,
        ([false, true, true, false, false, true, true, false, true, false, false, true,
          true, false, false, true] : List Bool)[i.val + j.val]? = some (u j) := by decide
  intro u hu
  obtain ⟨i, hi⟩ := hc u hu
  refine ⟨i, funext fun j => ?_⟩
  have h := congrArg (fun terms : List Bool => terms[i.val + j.val]?) metaAutomaticTwo_small
  rw [List.getElem?_map, List.getElem?_range (by omega), hi j] at h
  exact Option.some.inj h

private def sampleFactor (n : ℕ) (r : Fin 8) (u : Fin 3 → Bool) : Fin n → Bool :=
  fun j => xor (u ⟨((r.val + j.val) / 8) % 3, Nat.mod_lt _ (by decide)⟩)
    ([false, true, true, false].getD ((r.val + j.val) % 4) false)

private def smallFactors (n : ℕ) : Finset (Fin n → Bool) :=
  ((Finset.univ : Finset (Fin 8 × (Fin 3 → Bool))).filter
    (fun x => ¬ (x.2 0 = x.2 1 ∧ x.2 1 = x.2 2))).image
      (fun x => sampleFactor n x.1 x.2)

private theorem sampleFactor_occurrence (n i : ℕ) (r : Fin 8) (hn : n ≤ 17) :
    sampleFactor n r (InfiniteWord.factor metaAutomaticTwo 3 i) =
      InfiniteWord.factor metaAutomaticTwo n (8 * i + r.val) := by
  funext j
  simp only [sampleFactor, InfiniteWord.factor_apply]
  rw [block_formula (8 * i + r.val + j.val)]
  congr 1
  · congr 1
    omega
  · congr 1
    omega

private theorem smallFactors_eq (n : ℕ) (hn : n ≤ 17) :
    (smallFactors n : Set (Fin n → Bool)) = InfiniteWord.factorSet metaAutomaticTwo n := by
  ext v
  constructor
  · intro hv
    obtain ⟨⟨r, u⟩, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i, rfl⟩ := all_triples_occur u (Finset.mem_filter.mp hu).2
    exact ⟨8 * i.val + r.val, (sampleFactor_occurrence n i.val r hn).symm⟩
  · rintro ⟨i, rfl⟩
    let r : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
    apply Finset.mem_image.mpr
    refine ⟨(r, InfiniteWord.factor metaAutomaticTwo 3 (i / 8)), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [InfiniteWord.factor_apply] using no_constant_triple (i / 8)
    · simpa only [r, Nat.div_add_mod] using sampleFactor_occurrence n (i / 8) r hn

private def smallLists (n : ℕ) : Finset (List Bool) :=
  ((Finset.univ : Finset (Fin 8 × (Fin 3 → Bool))).filter
    (fun x => ¬ (x.2 0 = x.2 1 ∧ x.2 1 = x.2 2))).image
      (fun x => List.ofFn (sampleFactor n x.1 x.2))

private theorem small_lists_card (n : ℕ) : (smallFactors n).card = (smallLists n).card := by
  have h : smallLists n = (smallFactors n).image List.ofFn := by
    simp only [smallLists, smallFactors, Finset.image_image, Function.comp_def]
  rw [h]
  symm
  exact Finset.card_image_of_injective _ List.ofFn_injective

private theorem small_counts : ∀ n : Fin 18, (smallLists n.val).card =
    ([1, 2, 4, 6, 10, 12, 14, 16, 18, 20, 24, 28, 32, 36, 40, 44, 46, 48] : List ℕ).getD
      n.val 0 := by decide

private theorem complexity_small (n : ℕ) (hn : n ≤ 17) :
    wordFactorComplexity metaAutomaticTwo n =
      ([1, 2, 4, 6, 10, 12, 14, 16, 18, 20, 24, 28, 32, 36, 40, 44, 46, 48] : List ℕ).getD
        n 0 := by
  rw [wordFactorComplexity, ← smallFactors_eq n hn, Set.ncard_coe_finset]
  rw [small_lists_card]
  exact small_counts ⟨n, by omega⟩

private theorem sum_ceil (n : ℕ) :
    (∑ r : Fin 8, (n + r.val + 7) / 8) = n + 7 := by
  have hc : ∀ t : Fin 8, (∑ r : Fin 8, (t.val + r.val + 7) / 8) = t.val + 7 := by decide
  have hf (r : Fin 8) : (n + r.val + 7) / 8 = n / 8 + (n % 8 + r.val + 7) / 8 := by
    rw [show n + r.val + 7 = (n % 8 + r.val + 7) + 8 * (n / 8) by omega,
      Nat.add_mul_div_left _ _ (by decide)]
    omega
  simp only [hf, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h := hc ⟨n % 8, Nat.mod_lt _ (by decide)⟩
  change (∑ r : Fin 8, (n % 8 + r.val + 7) / 8) = n % 8 + 7 at h
  rw [h]
  omega

private theorem sum_hinge (n b : ℕ) (hb : 1 ≤ b) :
    (∑ r : Fin 8, ((n + r.val + 7) / 8 - b)) = n - (8 * b - 7) := by
  by_cases hn : n ≤ 8 * b - 7
  · have h (r : Fin 8) : (n + r.val + 7) / 8 - b = 0 := by omega
    simp only [h, Finset.sum_const_zero, Nat.sub_eq_zero_of_le hn]
  · have h (r : Fin 8) : b ≤ (n + r.val + 7) / 8 := by omega
    have hs : (∑ r : Fin 8, ((n + r.val + 7) / 8 - b + b)) =
        ∑ r : Fin 8, (n + r.val + 7) / 8 := by
      apply Finset.sum_congr rfl
      intro r _
      exact Nat.sub_add_cancel (h r)
    rw [Finset.sum_add_distrib, sum_ceil] at hs
    norm_num at hs
    omega

private def lowerCut (k : ℕ) : ℕ := 2 ^ k + 1

private def baseOffset (k : ℕ) : ℕ :=
  if k % 3 = 0 then 2 ^ (k - 1) else 2 ^ k

private def upperCut (k : ℕ) : ℕ :=
  if k % 3 = 0 then 7 * 2 ^ (k - 2) + 1
  else if k % 3 = 1 then 3 * 2 ^ (k - 1) + 1
  else lowerCut k

private def complexityValue (k n : ℕ) : ℤ :=
  2 * n + (baseOffset k : ℤ) - 2 +
    2 * ((n - lowerCut k : ℕ) : ℤ) - 2 * ((n - upperCut k : ℕ) : ℤ)

private theorem scale_parameters (k : ℕ) (hk : 4 ≤ k) :
    baseOffset k = 8 * baseOffset (k - 3) ∧
      lowerCut k = 8 * lowerCut (k - 3) - 7 ∧
      upperCut k = 8 * upperCut (k - 3) - 7 := by
  have hm : (k - 3) % 3 = k % 3 := by omega
  have hp : (2 : ℕ) ^ k = 8 * 2 ^ (k - 3) := by
    rw [show k = (k - 3) + 3 by omega, pow_add]
    norm_num
    omega
  have hp₁ : (2 : ℕ) ^ (k - 1) = 8 * 2 ^ (k - 3 - 1) := by
    rw [show k - 1 = (k - 3 - 1) + 3 by omega, pow_add]
    norm_num
    omega
  have hl : lowerCut k = 8 * lowerCut (k - 3) - 7 := by simp only [lowerCut, hp]; omega
  refine ⟨?_, hl, ?_⟩
  · simp only [baseOffset, hm]
    split <;> simp_all
  · simp only [upperCut, hm]
    split
    · have hp₂ : (2 : ℕ) ^ (k - 2) = 8 * 2 ^ (k - 3 - 2) := by
        rw [show k - 2 = (k - 3 - 2) + 3 by omega, pow_add]
        norm_num
        omega
      rw [hp₂]
      omega
    · split
      · rw [hp₁]
        omega
      · exact hl

private theorem value_recurrence (k n : ℕ) (hk : 4 ≤ k) :
    complexityValue k n =
      ∑ r : Fin 8, complexityValue (k - 3) ((n + r.val + 7) / 8) := by
  obtain ⟨hb, hl, hu⟩ := scale_parameters k hk
  have hlow : 1 ≤ lowerCut (k - 3) := by simp [lowerCut]
  have hupp : 1 ≤ upperCut (k - 3) := by
    unfold upperCut
    split <;> (try split) <;> simp_all [lowerCut]
  have hs : (∑ r : Fin 8, (((n + r.val + 7) / 8 : ℕ) : ℤ)) = ((n + 7 : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, sum_ceil]
  have hsl : (∑ r : Fin 8, ((((n + r.val + 7) / 8 - lowerCut (k - 3) : ℕ) : ℤ))) =
      ((n - lowerCut k : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, sum_hinge n _ hlow, ← hl]
  have hsu : (∑ r : Fin 8, ((((n + r.val + 7) / 8 - upperCut (k - 3) : ℕ) : ℤ))) =
      ((n - upperCut k : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, sum_hinge n _ hupp, ← hu]
  simp only [complexityValue, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hs, hsl, hsu, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hb, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
  ring

private theorem complexity_dyadic (k n : ℕ) (hk : 1 ≤ k)
    (hlo : 2 ^ k ≤ n) (hhi : n ≤ 2 ^ (k + 1) + 1) :
    (wordFactorComplexity metaAutomaticTwo n : ℤ) = complexityValue k n := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    by_cases hsmall : k ≤ 3
    · have hn : n ≤ 17 := by
        have hp : (2 : ℕ) ^ (k + 1) ≤ 2 ^ 4 :=
          Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at hp
        omega
      rw [complexity_small n hn]
      obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      all_goals
        norm_num at hlo hhi
        interval_cases n <;> norm_num [complexityValue, baseOffset, lowerCut, upperCut]
    · have hk₄ : 4 ≤ k := by omega
      have hp : (2 : ℕ) ^ k = 8 * 2 ^ (k - 3) := by
        rw [show k = (k - 3) + 3 by omega, pow_add]
        norm_num
        omega
      have hn : 15 ≤ n := by
        have h16 : (2 : ℕ) ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk₄
        norm_num at h16
        omega
      rw [factor_count n hn, Nat.cast_sum, value_recurrence k n hk₄]
      apply Finset.sum_congr rfl
      intro r _
      apply ih (k - 3) (by omega) _ (by omega)
      · rw [hp] at hlo
        omega
      · rw [pow_succ, hp] at hhi
        rw [pow_succ]
        omega

private theorem value_low (k n : ℕ) (hn : n ≤ lowerCut k)
    (hc : lowerCut k ≤ upperCut k) :
    complexityValue k n = 2 * n + (baseOffset k : ℤ) - 2 := by
  have hu : n ≤ upperCut k := hn.trans hc
  simp only [complexityValue, Nat.sub_eq_zero_of_le hn, Nat.sub_eq_zero_of_le hu,
    Nat.cast_zero, mul_zero, add_zero, sub_zero]

private theorem value_middle (k n : ℕ) (hn : lowerCut k ≤ n) (hu : n ≤ upperCut k) :
    complexityValue k n = 4 * n + (baseOffset k : ℤ) - 2 - 2 * (lowerCut k : ℤ) := by
  simp only [complexityValue, Nat.sub_eq_zero_of_le hu, Nat.cast_sub hn,
    Nat.cast_zero, mul_zero, sub_zero]
  ring

private theorem value_high (k n : ℕ) (hl : lowerCut k ≤ n) (hu : upperCut k ≤ n) :
    complexityValue k n =
      2 * n + (baseOffset k : ℤ) - 2 + 2 * (upperCut k : ℤ) - 2 * (lowerCut k : ℤ) := by
  simp only [complexityValue, Nat.cast_sub hl, Nat.cast_sub hu]
  ring

private theorem value_residue_zero (k n : ℕ) (hk : 1 ≤ k) (hm : k % 3 = 0) :
    (n ≤ 2 ^ k + 1 → complexityValue k n = 2 * n + (2 ^ (k - 1) - 2)) ∧
      (2 ^ k + 1 ≤ n ∧ n ≤ 7 * 2 ^ (k - 2) + 1 →
        complexityValue k n = 4 * n - (3 * 2 ^ (k - 1) + 4)) ∧
      (7 * 2 ^ (k - 2) + 1 ≤ n →
        complexityValue k n = 2 * n + (2 ^ (k + 1) - 2)) := by
  have hk₃ : 3 ≤ k := by omega
  have hp : (2 : ℕ) ^ k = 4 * 2 ^ (k - 2) := by
    calc
      _ = 2 ^ ((k - 2) + 2) := congrArg (fun j => (2 : ℕ) ^ j) (by omega)
      _ = _ := by rw [pow_add]; norm_num; omega
  have hc : lowerCut k ≤ upperCut k := by
    simp only [lowerCut, upperCut, hm, ite_eq_left, hp]
    omega
  have h₁ : (2 : ℤ) ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
    ring
  have h₂ : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
    calc
      _ = 2 ^ ((k - 1) + 1) := congrArg (fun j => (2 : ℤ) ^ j) (by omega)
      _ = _ := by rw [pow_succ]; ring
  have h₃ : (2 : ℤ) ^ (k + 1) = 4 * 2 ^ (k - 1) := by rw [pow_succ, h₂]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    rw [value_low k n hn hc]
    simp only [baseOffset, hm, ite_eq_left, Nat.cast_pow, Nat.cast_ofNat]
    ring
  · rintro ⟨hl, hu⟩
    have hu' : n ≤ upperCut k := by simpa only [upperCut, hm, ite_eq_left] using hu
    rw [value_middle k n hl hu']
    simp only [baseOffset, lowerCut, hm, ite_eq_left, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
    rw [h₂]
    ring
  · intro hu
    have hu' : upperCut k ≤ n := by simpa only [upperCut, hm, ite_eq_left] using hu
    rw [value_high k n (hc.trans hu') hu']
    simp only [baseOffset, lowerCut, upperCut, hm, ite_eq_left, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [h₃, h₂, h₁]
    ring

private theorem value_residue_one (k n : ℕ) (hk : 1 ≤ k) (hm : k % 3 = 1) :
    (n ≤ 2 ^ k + 1 → complexityValue k n = 2 * n + (2 ^ k - 2)) ∧
      (2 ^ k + 1 ≤ n ∧ n ≤ 3 * 2 ^ (k - 1) + 1 →
        complexityValue k n = 4 * n - (2 ^ k + 4)) ∧
      (3 * 2 ^ (k - 1) + 1 ≤ n →
        complexityValue k n = 2 * n + (2 ^ (k + 1) - 2)) := by
  have hp : (2 : ℕ) ^ k = 2 * 2 ^ (k - 1) := by
    calc
      _ = 2 ^ ((k - 1) + 1) := congrArg (fun j => (2 : ℕ) ^ j) (by omega)
      _ = _ := by rw [pow_succ]; omega
  have hc : lowerCut k ≤ upperCut k := by
    simp only [lowerCut, upperCut, hm, (by decide : (1 : ℕ) ≠ 0), ite_false, ite_eq_left, hp]
    omega
  have h₂ : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
    calc
      _ = 2 ^ ((k - 1) + 1) := congrArg (fun j => (2 : ℤ) ^ j) (by omega)
      _ = _ := by rw [pow_succ]; ring
  have h₃ : (2 : ℤ) ^ (k + 1) = 4 * 2 ^ (k - 1) := by rw [pow_succ, h₂]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    rw [value_low k n hn hc]
    simp only [baseOffset, hm, (by decide : (1 : ℕ) ≠ 0), ite_false, Nat.cast_pow, Nat.cast_ofNat]
    ring
  · rintro ⟨hl, hu⟩
    have hu' : n ≤ upperCut k := by
      simpa only [upperCut, hm, (by decide : (1 : ℕ) ≠ 0), ite_false, ite_eq_left] using hu
    rw [value_middle k n hl hu']
    simp only [baseOffset, lowerCut, hm, (by decide : (1 : ℕ) ≠ 0),
      ite_false, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
    ring
  · intro hu
    have hu' : upperCut k ≤ n := by
      simpa only [upperCut, hm, (by decide : (1 : ℕ) ≠ 0), ite_false, ite_eq_left] using hu
    rw [value_high k n (hc.trans hu') hu']
    simp only [baseOffset, lowerCut, upperCut, hm, (by decide : (1 : ℕ) ≠ 0),
      ite_false, ite_eq_left, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [h₃, h₂]
    ring

private theorem value_residue_two (k n : ℕ) (hm : k % 3 = 2) :
    complexityValue k n = 2 * n + (2 ^ k - 2) := by
  simp only [complexityValue, baseOffset, upperCut, hm, (by decide : (2 : ℕ) ≠ 0),
        (by decide : (2 : ℕ) ≠ 1),
      ite_false, Nat.cast_pow, Nat.cast_ofNat]
  ring

@[expose] public section

/-- **Factor complexity of $\mathcal{M}_2$.** Let $p(n)$ be the factor complexity of the
meta-automatic sequence $\mathcal{M}_2$. Then $p(1) = 2$, and for every $n \ge 2$, writing
$k = \lfloor \log_2 n \rfloor$ (so that $2^k \le n < 2^{k+1}$), the following hold.
If $k \equiv 0 \pmod 3$, then $p(n) = 2n + 2^{k-1} - 2$ when $n \le 2^k + 1$,
$p(n) = 4n - (3 \cdot 2^{k-1} + 4)$ when $2^k + 1 \le n \le 7 \cdot 2^{k-2} + 1$, and
$p(n) = 2n + 2^{k+1} - 2$ when $n \ge 7 \cdot 2^{k-2} + 1$.
If $k \equiv 1 \pmod 3$, then $p(n) = 2n + 2^k - 2$ when $n \le 2^k + 1$,
$p(n) = 4n - (2^k + 4)$ when $2^k + 1 \le n \le 3 \cdot 2^{k-1} + 1$, and
$p(n) = 2n + 2^{k+1} - 2$ when $n \ge 3 \cdot 2^{k-1} + 1$.
If $k \equiv 2 \pmod 3$, then $p(n) = 2n + 2^k - 2$.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Proposition 37 (`jis-2026-26.4.1-prop-37`). -/
public theorem metaAutomaticTwo_complexity_formula :
    wordFactorComplexity metaAutomaticTwo 1 = 2 ∧
    ∀ n : ℕ, 2 ≤ n →
      (Nat.log 2 n % 3 = 0 →
        (n ≤ 2 ^ Nat.log 2 n + 1 → (wordFactorComplexity metaAutomaticTwo n : ℤ) =
          2 * n + (2 ^ (Nat.log 2 n - 1) - 2)) ∧
        (2 ^ Nat.log 2 n + 1 ≤ n ∧ n ≤ 7 * 2 ^ (Nat.log 2 n - 2) + 1 →
          (wordFactorComplexity metaAutomaticTwo n : ℤ) =
            4 * n - (3 * 2 ^ (Nat.log 2 n - 1) + 4)) ∧
        (7 * 2 ^ (Nat.log 2 n - 2) + 1 ≤ n → (wordFactorComplexity metaAutomaticTwo n : ℤ) =
          2 * n + (2 ^ (Nat.log 2 n + 1) - 2))) ∧
      (Nat.log 2 n % 3 = 1 →
        (n ≤ 2 ^ Nat.log 2 n + 1 → (wordFactorComplexity metaAutomaticTwo n : ℤ) =
          2 * n + (2 ^ Nat.log 2 n - 2)) ∧
        (2 ^ Nat.log 2 n + 1 ≤ n ∧ n ≤ 3 * 2 ^ (Nat.log 2 n - 1) + 1 →
          (wordFactorComplexity metaAutomaticTwo n : ℤ) = 4 * n - (2 ^ Nat.log 2 n + 4)) ∧
        (3 * 2 ^ (Nat.log 2 n - 1) + 1 ≤ n → (wordFactorComplexity metaAutomaticTwo n : ℤ) =
          2 * n + (2 ^ (Nat.log 2 n + 1) - 2))) ∧
      (Nat.log 2 n % 3 = 2 →
        (wordFactorComplexity metaAutomaticTwo n : ℤ) = 2 * n + (2 ^ Nat.log 2 n - 2))
    := by
  refine ⟨?_, ?_⟩
  · simpa using complexity_small 1 (by decide)
  · intro n hn
    have hlo : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hhi : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hk : 1 ≤ Nat.log 2 n := by
      by_contra h
      have he : Nat.log 2 n = 0 := by omega
      rw [he] at hhi
      norm_num at hhi
      omega
    have h := complexity_dyadic (Nat.log 2 n) n hk hlo (by omega)
    rw [h]
    exact ⟨fun hm => value_residue_zero _ _ hk hm,
      fun hm => value_residue_one _ _ hk hm, fun hm => value_residue_two _ _ hm⟩

end

end MetaMathlibExt
