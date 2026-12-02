/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.BorelCantelli

/-!
# Validity, uniqueness and novelty of generated molecules

GuacaMol uses three separate runs with a positive quota `N` (10,000 in the paper). Validity
counts successful parses in the first `N` draws; uniqueness counts different canonical molecules
in the first `N` successful parses; novelty counts molecules outside the benchmark reference
library among the first `N` different canonical molecules. The reference is processed ChEMBL,
regardless of what trained the generator. `parse` returns `none` for an invalid string and
`some m` for a valid string with canonical identity `m`.

The three `…Score` functions read a finite observation of a run. They return `none` for a zero
quota or an unfinished run, never a fallback score. In contrast, the three `…Fraction` functions
summarize *one* finite batch, with rational division by zero defined to be zero. Their product
identities concern that batch, not the scores of separate experiments. Reordering a completed
collection preserves its fractions; reordering a longer stream can change which draws are kept.

## Reference

- N. Brown, M. Fiscato, M. H. S. Segler and A. C. Vaucher, *GuacaMol: Benchmarking Models for
  de Novo Molecular Design*, Appendix §8.2, “Implementation details: Distribution-learning
  benchmarks”, <https://arxiv.org/abs/1811.09621v2>.
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.DistributionLearningScores

variable {α β : Type*}

/-- Fraction of a batch that parses, counting multiplicities. It is zero on an empty batch;
for a nonempty batch of exactly the validity quota it is the benchmark value. -/
def validityFraction (parse : α → Option β) (xs : List α) : ℚ :=
  ((xs.filterMap parse).length : ℚ) / xs.length

/-- Fraction of distinct canonical molecules in a list of valid parses, counting every valid
occurrence in the denominator. The empty list gives zero, not a completed benchmark run. -/
def uniquenessFraction [DecidableEq β] (ms : List β) : ℚ :=
  (ms.toFinset.card : ℚ) / ms.length

/-- Fraction of a finite set of canonical molecules outside the benchmark reference `T`.
The empty set gives zero by rational division, not a completed novelty score. -/
def noveltyFraction [DecidableEq β] (T U : Finset β) : ℚ :=
  ((U \ T).card : ℚ) / U.card

/-- Validity on the first `N` draws, or `none` if `N = 0` or fewer draws have been observed. -/
def validityScore (N : ℕ) (parse : α → Option β) (xs : List α) : Option ℚ :=
  if 0 < N ∧ N ≤ xs.length then some (validityFraction parse (xs.take N)) else none

/-- Uniqueness on the first `N` valid canonical parses, retaining repetitions. A zero quota or
fewer than `N` valid draws leaves the benchmark score undefined. -/
def uniquenessScore [DecidableEq β] (N : ℕ) (parse : α → Option β) (xs : List α) : Option ℚ :=
  let ms := xs.filterMap parse
  if 0 < N ∧ N ≤ ms.length then some (uniquenessFraction (ms.take N)) else none

/-- Novelty on the first `N` distinct valid canonical molecules. A zero quota or fewer than `N`
different molecules leaves the score undefined, including when a generator repeats forever. -/
def noveltyScore [DecidableEq β] (N : ℕ) (parse : α → Option β) (T : Finset β)
    (xs : List α) : Option ℚ :=
  let ms := (xs.filterMap parse).eraseDups
  if 0 < N ∧ N ≤ ms.length then some (noveltyFraction T (ms.take N).toFinset) else none

private theorem ratio_bounds {a b : ℕ} (h : a ≤ b) : (a : ℚ) / b ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg _)⟩

private theorem ratio_zero {a b : ℕ} (h : a ≤ b) : (a : ℚ) / b = 0 ↔ a = 0 := by
  rw [div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero]
  omega

private theorem ratio_one {a b : ℕ} (hb : 0 < b) : (a : ℚ) / b = 1 ↔ a = b := by
  rw [div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hb.ne'), Nat.cast_inj]

/-- On any batch, even empty, the validity fraction lies between zero and one. -/
theorem validityFraction_bounds (parse : α → Option β) (xs : List α) :
    validityFraction parse xs ∈ Set.Icc 0 1 :=
  ratio_bounds (List.length_filterMap_le _ _)

/-- On any list of valid parses, even empty, the uniqueness fraction is in `[0,1]`. -/
theorem uniquenessFraction_bounds [DecidableEq β] (ms : List β) :
    uniquenessFraction ms ∈ Set.Icc 0 1 := ratio_bounds ms.toFinset_card_le

/-- For any finite reference and sample sets, even empty, the novelty fraction is in `[0,1]`. -/
theorem noveltyFraction_bounds [DecidableEq β] (T U : Finset β) :
    noveltyFraction T U ∈ Set.Icc 0 1 := ratio_bounds (Finset.card_le_card Finset.sdiff_subset)

/-- The batch validity fraction is zero iff no sampled string parses, including the empty batch. -/
theorem validityFraction_eq_zero_iff (parse : α → Option β) (xs : List α) :
    validityFraction parse xs = 0 ↔ ∀ x ∈ xs, parse x = none := by
  change ((_ : ℕ) : ℚ) / _ = 0 ↔ _
  rw [ratio_zero (List.length_filterMap_le _ _), List.length_eq_zero_iff, List.filterMap_eq_nil_iff]

/-- In a nonempty batch, the validity fraction is one iff every draw parses to a molecule. -/
theorem validityFraction_eq_one_iff (parse : α → Option β) {xs : List α} (h : 0 < xs.length) :
    validityFraction parse xs = 1 ↔ ∀ x ∈ xs, (parse x).isSome := by
  rw [validityFraction, ratio_one h, List.length_filterMap_eq_countP, List.countP_eq_length_filter,
    List.length_filter_eq_length_iff]

/-- The batch uniqueness fraction is zero iff the list of valid parses is empty. This totalized
value is not a score attainable by a completed positive-quota uniqueness run. -/
theorem uniquenessFraction_eq_zero_iff [DecidableEq β] (ms : List β) :
    uniquenessFraction ms = 0 ↔ ms = [] := by
  rw [uniquenessFraction, ratio_zero ms.toFinset_card_le, Finset.card_eq_zero,
    List.toFinset_eq_empty_iff]

/-- On a nonempty list of valid parses, the uniqueness fraction is one iff no molecule repeats
after canonicalization. -/
theorem uniquenessFraction_eq_one_iff [DecidableEq β] {ms : List β} (h : 0 < ms.length) :
    uniquenessFraction ms = 1 ↔ ms.Nodup := by
  rw [uniquenessFraction, ratio_one h]
  exact Multiset.toFinset_card_eq_card_iff_nodup (m := (ms : Multiset β))

/-- For `n > 0` valid parses, the batch uniqueness fraction is at least `1/n`. -/
theorem one_div_le_uniquenessFraction [DecidableEq β] {ms : List β} (h : 0 < ms.length) :
    1 / (ms.length : ℚ) ≤ uniquenessFraction ms := by
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil ms (List.length_pos_iff.mp h)
  have hc := Finset.one_le_card.mpr ⟨m, List.mem_toFinset.mpr hm⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

/-- The batch novelty fraction is zero iff the benchmark reference contains every sampled
molecule. This includes an empty sample set by totalization. -/
theorem noveltyFraction_eq_zero_iff [DecidableEq β] (T U : Finset β) :
    noveltyFraction T U = 0 ↔ U ⊆ T := by
  rw [noveltyFraction, ratio_zero (Finset.card_le_card Finset.sdiff_subset), Finset.card_eq_zero,
    Finset.sdiff_eq_empty_iff_subset]

/-- For a nonempty sample set, the novelty fraction is one iff the sample set is disjoint from
the benchmark reference library. -/
theorem noveltyFraction_eq_one_iff [DecidableEq β] (T : Finset β) {U : Finset β} (h : U.Nonempty) :
    noveltyFraction T U = 1 ↔ Disjoint U T := by
  rw [noveltyFraction, ratio_one h.card_pos, ← Finset.sdiff_eq_self_iff_disjoint]
  exact ⟨fun hc ↦ Finset.eq_of_subset_of_card_le Finset.sdiff_subset hc.ge, congrArg Finset.card⟩

/-- For one batch with a successful parse, its validity fraction times its uniqueness fraction
counts distinct valid molecules per original draw. This does not multiply separate run scores. -/
theorem validity_mul_uniqueness [DecidableEq β] (parse : α → Option β) {xs : List α}
    (h : 0 < (xs.filterMap parse).length) :
    validityFraction parse xs * uniquenessFraction (xs.filterMap parse) =
      ((xs.filterMap parse).toFinset.card : ℚ) / xs.length := by
  rw [mul_comm]
  exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr h.ne')

/-- On one batch with a successful parse, the three fractions multiply to the number of novel
canonical molecules per original draw. This does not combine three independently sampled scores. -/
theorem validity_mul_uniqueness_mul_novelty [DecidableEq β] (parse : α → Option β) {xs : List α}
    (T : Finset β) (h : 0 < (xs.filterMap parse).length) :
    validityFraction parse xs * uniquenessFraction (xs.filterMap parse) *
        noveltyFraction T (xs.filterMap parse).toFinset =
      (((xs.filterMap parse).toFinset \ T).card : ℚ) / xs.length := by
  rw [validity_mul_uniqueness parse h, mul_comm]
  apply div_mul_div_cancel₀
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp h)
  exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨m, List.mem_toFinset.mpr hm⟩).ne'

/-- Reordering one complete batch changes none of its three fractions, even if all parses fail.
This does not assert invariance under reordering draws across a stopping boundary. -/
theorem fractions_perm [DecidableEq β] (parse : α → Option β) (T : Finset β) {xs ys : List α}
    (h : xs.Perm ys) : validityFraction parse xs = validityFraction parse ys ∧
      uniquenessFraction (xs.filterMap parse) = uniquenessFraction (ys.filterMap parse) ∧
      noveltyFraction T (xs.filterMap parse).toFinset =
        noveltyFraction T (ys.filterMap parse).toFinset := by
  have hp := h.filterMap parse
  simp only [validityFraction, uniquenessFraction, hp.length_eq, h.length_eq,
    List.toFinset_eq_of_perm _ _ hp, and_self]

/-- Enlarging the benchmark reference library cannot increase the novelty fraction of a fixed
finite sample set, even if the sample set is empty. -/
theorem noveltyFraction_antitone [DecidableEq β] (U : Finset β) :
    Antitone (fun T ↦ noveltyFraction T U) := by
  intro T T' h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.sdiff_subset_sdiff (Finset.Subset.refl U) h))) (Nat.cast_nonneg _)

private theorem distinct_nodup [DecidableEq β] (ms : List β) : ms.eraseDups.Nodup := by
  cases ms with
  | nil => simp
  | cons a as =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, distinct_nodup _⟩
termination_by ms.length
decreasing_by simpa using Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem distinct_set [DecidableEq β] (ms : List β) :
    ms.eraseDups.toFinset = ms.toFinset := by ext; simp

private theorem distinct_length [DecidableEq β] (ms : List β) :
    ms.eraseDups.length = ms.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (distinct_nodup ms), distinct_set]

/-- After at least `N > 0` draws, validity counts the parses in the first `N` and divides by `N`. -/
theorem validityScore_completed {N : ℕ} (parse : α → Option β) {xs : List α}
    (hN : 0 < N) (h : N ≤ xs.length) :
    validityScore N parse xs = some ((((xs.take N).filterMap parse).length : ℚ) / N) := by
  simp [validityScore, hN, h, validityFraction]

/-- Given at least `N > 0` successful parses, uniqueness counts distinct molecules in the first
`N` valid parses and divides by `N`, not by the number of attempted draws. -/
theorem uniquenessScore_completed [DecidableEq β] {N : ℕ} (parse : α → Option β) {xs : List α}
    (hN : 0 < N) (h : N ≤ (xs.filterMap parse).length) :
    uniquenessScore N parse xs = some ((((xs.filterMap parse).take N).toFinset.card : ℚ) / N) := by
  simp [uniquenessScore, hN, h, uniquenessFraction]

/-- Given at least `N > 0` distinct successful parses, novelty counts those outside `T` in the
first `N` distinct molecules and divides by `N`, not by the number of draws or valid parses. -/
theorem noveltyScore_completed [DecidableEq β] {N : ℕ} (parse : α → Option β) (T : Finset β)
    {xs : List α} (hN : 0 < N) (h : N ≤ (xs.filterMap parse).toFinset.card) :
    noveltyScore N parse T xs = some
      ((((((xs.filterMap parse).eraseDups).take N).toFinset \ T).card : ℚ) / N) := by
  have hl : N ≤ ((xs.filterMap parse).eraseDups).length := by rwa [distinct_length]
  have hd := (distinct_nodup (xs.filterMap parse)).sublist (List.take_sublist N _)
  simp [noveltyScore, hN, hl, noveltyFraction, List.toFinset_card_of_nodup hd]

/-- Permuting the observations in each experiment preserves its score when the validity list has
exactly `N > 0` draws, the uniqueness list exactly `N` valid parses, and the novelty list exactly
`N` different valid molecules. The three lists need not be related. For longer observations,
permuting draws across a stopping boundary need not preserve a score. -/
theorem completedScores_perm [DecidableEq β] {N : ℕ} (hN : 0 < N) (parse : α → Option β)
    (T : Finset β) {a a' b b' c c' : List α} (ha : a.Perm a') (hb : b.Perm b') (hc : c.Perm c')
    (hA : a.length = N) (hB : (b.filterMap parse).length = N)
    (hC : (c.filterMap parse).toFinset.card = N) :
    validityScore N parse a = validityScore N parse a' ∧
    uniquenessScore N parse b = uniquenessScore N parse b' ∧
    noveltyScore N parse T c = noveltyScore N parse T c' := by
  have hA' := ha.length_eq.symm.trans hA
  have pb := hb.filterMap parse
  have hB' := pb.length_eq.symm.trans hB
  have pc := List.toFinset_eq_of_perm _ _ (hc.filterMap parse)
  have hC' := (congrArg Finset.card pc).symm.trans hC
  refine ⟨?_, ?_, ?_⟩
  · rw [validityScore_completed parse hN hA.ge, validityScore_completed parse hN hA'.ge,
      List.take_of_length_le hA.le, List.take_of_length_le hA'.le, (ha.filterMap parse).length_eq]
  · rw [uniquenessScore_completed parse hN hB.ge, uniquenessScore_completed parse hN hB'.ge,
      List.take_of_length_le hB.le, List.take_of_length_le hB'.le, List.toFinset_eq_of_perm _ _ pb]
  · rw [noveltyScore_completed parse T hN hC.ge, noveltyScore_completed parse T hN hC'.ge,
      List.take_of_length_le ((distinct_length _).trans hC).le,
      List.take_of_length_le ((distinct_length _).trans hC').le, distinct_set, distinct_set, pc]

/-- A completed positive-quota uniqueness experiment has score at least `1/N` and at most one. -/
theorem uniquenessScore_bounds [DecidableEq β] {N : ℕ} (parse : α → Option β) {xs : List α}
    {q : ℚ} (h : uniquenessScore N parse xs = some q) : q ∈ Set.Icc (1 / (N : ℚ)) 1 := by
  simp only [uniquenessScore] at h
  split at h
  · rename_i hg
    cases h
    have hl := List.length_take (i := N) (l := xs.filterMap parse) |>.trans (min_eq_left hg.2)
    refine ⟨?_, (uniquenessFraction_bounds _).2⟩
    simpa only [hl] using one_div_le_uniquenessFraction (ms := (xs.filterMap parse).take N)
      (hl.symm ▸ hg.1)
  · contradiction

/-- For `N > 0` and at least `N` draws, validity scores zero iff none of the first `N` parse,
and one iff all of them parse. -/
theorem validityScore_endpoints {N : ℕ} (parse : α → Option β) {xs : List α}
    (hN : 0 < N) (h : N ≤ xs.length) :
    (validityScore N parse xs = some 0 ↔ ∀ x ∈ xs.take N, parse x = none) ∧
    (validityScore N parse xs = some 1 ↔ ∀ x ∈ xs.take N, (parse x).isSome) := by
  simp only [validityScore, hN, h, and_self, ↓reduceIte, Option.some.injEq]
  exact ⟨validityFraction_eq_zero_iff _ _, validityFraction_eq_one_iff _
    (by simpa only [List.length_take, min_eq_left h] using hN)⟩

/-- For a positive quota reached by the valid draws, uniqueness never scores zero and scores
one iff the first `N` successful parses are pairwise distinct as canonical molecules. -/
theorem uniquenessScore_endpoints [DecidableEq β] {N : ℕ} (parse : α → Option β) {xs : List α}
    (hN : 0 < N) (h : N ≤ (xs.filterMap parse).length) : uniquenessScore N parse xs ≠ some 0 ∧
    (uniquenessScore N parse xs = some 1 ↔ ((xs.filterMap parse).take N).Nodup) := by
  have hl : 0 < ((xs.filterMap parse).take N).length := by simpa [h] using hN
  simp only [uniquenessScore, hN, h, and_self, ↓reduceIte, ne_eq, Option.some.injEq,
    uniquenessFraction_eq_zero_iff]
  exact ⟨List.length_pos_iff.mp hl, uniquenessFraction_eq_one_iff hl⟩

/-- For a positive quota reached by distinct valid draws, novelty scores zero iff the first
`N` distinct molecules all belong to the reference, and one iff none belong to it. -/
theorem noveltyScore_endpoints [DecidableEq β] {N : ℕ} (parse : α → Option β) (T : Finset β)
    {xs : List α} (hN : 0 < N) (h : N ≤ (xs.filterMap parse).toFinset.card) :
    let U := (((xs.filterMap parse).eraseDups).take N).toFinset
    (noveltyScore N parse T xs = some 0 ↔ U ⊆ T) ∧
    (noveltyScore N parse T xs = some 1 ↔ Disjoint U T) := by
  have hl : N ≤ ((xs.filterMap parse).eraseDups).length := by rwa [distinct_length]
  have hp : 0 < (((xs.filterMap parse).eraseDups).take N).length := by simpa [hl] using hN
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hp)
  simp only [noveltyScore, hN, hl, and_self, ↓reduceIte, Option.some.injEq]
  exact ⟨noveltyFraction_eq_zero_iff _ _,
    noveltyFraction_eq_one_iff _ ⟨m, List.mem_toFinset.mpr hm⟩⟩

/-- For any defined novelty run, enlarging the reference library still gives a defined score,
no greater than before: the reference plays no part in the stopping rule. -/
theorem noveltyScore_antitone [DecidableEq β] {N : ℕ} (parse : α → Option β) {T T' : Finset β}
    (hT : T ⊆ T') {xs : List α} {q : ℚ} (hq : noveltyScore N parse T xs = some q) :
    ∃ q' ≤ q, noveltyScore N parse T' xs = some q' := by
  simp only [noveltyScore] at hq ⊢
  split at hq
  · rename_i h
    cases hq
    exact ⟨_, noveltyFraction_antitone _ hT, ite_eq_left h⟩
  · contradiction

/-- Every defined validity score is between zero and one; an unfinished run is not scored. -/
theorem validityScore_bounds {N : ℕ} (parse : α → Option β) {xs : List α} {q : ℚ}
    (h : validityScore N parse xs = some q) : q ∈ Set.Icc 0 1 := by
  unfold validityScore at h
  split at h
  · cases h
    exact validityFraction_bounds _ _
  · contradiction

/-- Every defined novelty score is between zero and one; an unfinished run is not scored. -/
theorem noveltyScore_bounds [DecidableEq β] {N : ℕ} (parse : α → Option β) (T : Finset β)
    {xs : List α} {q : ℚ} (h : noveltyScore N parse T xs = some q) : q ∈ Set.Icc 0 1 := by
  simp only [noveltyScore] at h
  split at h
  · cases h
    exact noveltyFraction_bounds _ _
  · contradiction

/-- For any observed draws all of whose successful parses belong to the reference set, every
completed novelty experiment scores zero; no score is asserted without completion. -/
theorem noveltyScore_eq_zero_of_mem [DecidableEq β] {N : ℕ} (parse : α → Option β) (T : Finset β)
    {xs : List α} {q : ℚ} (hs : ∀ m ∈ xs.filterMap parse, m ∈ T)
    (hq : noveltyScore N parse T xs = some q) : q = 0 := by
  simp only [noveltyScore] at hq
  split at hq
  · cases hq
    apply (noveltyFraction_eq_zero_iff _ _).2
    intro m hm
    apply hs
    exact List.mem_eraseDups.mp (List.mem_of_mem_take (List.mem_toFinset.mp hm))
  · contradiction

section Completion

open MeasureTheory ProbabilityTheory Filter Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem hits_often [MeasurableSpace α] {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) {s : Set α} (hs : MeasurableSet s) {p : ENNReal} (hp : p ≠ 0)
    (hlaw : ∀ i, μ (X i ⁻¹' s) = p) : ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, X i ω ∈ s := by
  let A (i : ℕ) := X i ⁻¹' s
  have hm (i : ℕ) : MeasurableSet (A i) := hX i hs
  have hind : iIndepSet A μ := (iIndepSet_iff_meas_biInter hm).2 fun t ↦
    hi.measure_inter_preimage_eq_mul t (sets := fun _ ↦ s) fun _ _ ↦ hs
  have ht : ∑' i, μ (A i) = ⊤ := by simp only [A, hlaw, ENNReal.tsum_const_eq_top_of_ne_zero hp]
  have hae : ∀ᵐ ω ∂μ, ω ∈ limsup A atTop :=
    (ae_iff_prob_eq_one (measurableSet_setOfPred.mp (MeasurableSet.measurableSet_limsup hm))).2
      (measure_limsup_eq_one hm hind ht)
  exact hae.mono fun _ h ↦ mem_limsup_iff_frequently_mem.mp h

private theorem enough_valid (parse : α → Option β) {x : ℕ → α}
    (hf : ∃ᶠ i in atTop, (parse (x i)).isSome) (N : ℕ) :
    ∃ k, N ≤ (((List.range k).map x).filterMap parse).length := by
  induction N with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨i, hi, hv⟩ := frequently_atTop.mp hf k
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hv
    have hle := (((List.range_sublist.mpr hi).map x).filterMap parse).length_le
    refine ⟨i + 1, ?_⟩
    simpa [List.range_succ, hm] using Nat.succ_le_succ (hk.trans hle)

/-- If the valid-input set is measurable and independent measurable draws each land in it with
the same positive probability `p`, every positive uniqueness quota is reached in finite time almost
surely on the underlying probability space. There is no attempt cap. -/
theorem ae_uniquenessScore_completes [MeasurableSpace α] [DecidableEq β] {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (parse : α → Option β)
    (hs : MeasurableSet {x | (parse x).isSome}) {p : ENNReal} (hp : 0 < p)
    (hlaw : ∀ i, μ (X i ⁻¹' {x | (parse x).isSome}) = p) {N : ℕ} (hN : 0 < N) :
    ∀ᵐ ω ∂μ, ∃ k, (uniquenessScore N parse ((List.range k).map (fun i ↦ X i ω))).isSome := by
  filter_upwards [hits_often hX hi hs hp.ne' hlaw] with ω hω
  obtain ⟨k, hk⟩ := enough_valid parse hω N
  exact ⟨k, by rw [uniquenessScore_completed parse hN hk]; rfl⟩

/-- Suppose independent measurable draws give each of the molecules in a finite set of size at
least `N > 0` a constant positive probability, with measurable parse fibers. Then almost surely a
finite prefix completes the novelty run, for any reference library. -/
theorem ae_noveltyScore_completes [MeasurableSpace α] [DecidableEq β] {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (parse : α → Option β) (T B : Finset β)
    (hs : ∀ m ∈ B, MeasurableSet {x | parse x = some m}) {p : β → ENNReal}
    (hp : ∀ m ∈ B, 0 < p m) (hlaw : ∀ m ∈ B, ∀ i, μ (X i ⁻¹' {x | parse x = some m}) = p m)
    {N : ℕ} (hN : 0 < N) (hc : N ≤ B.card) :
    ∀ᵐ ω ∂μ, ∃ k, (noveltyScore N parse T ((List.range k).map (fun i ↦ X i ω))).isSome := by
  have ha : ∀ᵐ ω ∂μ, ∀ m : B, ∃ i, parse (X i ω) = some m.val :=
    ae_all_iff.mpr fun m ↦ (hits_often hX hi (hs m m.prop) (hp m m.prop).ne'
      (hlaw m m.prop)).mono fun _ h ↦ h.exists
  filter_upwards [ha] with ω hω
  choose j hj using hω
  let k := Finset.univ.sup j + 1
  have hsub : B ⊆ (((List.range k).map fun i ↦ X i ω).filterMap parse).toFinset := by
    intro m hm
    let b : B := ⟨m, hm⟩
    apply List.mem_toFinset.mpr
    exact List.mem_filterMap.mpr ⟨_, List.mem_map.mpr ⟨j b, List.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ b))), rfl⟩, hj b⟩
  have hlen := hc.trans (Finset.card_le_card hsub)
  exact ⟨k, by rw [noveltyScore_completed parse T hN hlen]; rfl⟩

omit [IsProbabilityMeasure μ]

/-- Two independent measurable draws from a nonempty finite library with measurable singletons
agree with probability `1/M` if every singleton has probability `1/M` under both draws, where
`M` is the library size. -/
private theorem prob_repeat_uniform [Fintype β] [Nonempty β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {X Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (hi : X ⟂ᵢ[μ] Y) (huX : ∀ m : β, μ (X ⁻¹' {m}) = (Fintype.card β : ENNReal)⁻¹)
    (huY : ∀ m : β, μ (Y ⁻¹' {m}) = (Fintype.card β : ENNReal)⁻¹) :
    μ {ω | X ω = Y ω} = (Fintype.card β : ENNReal)⁻¹ := by
  classical
  let A (m : β) := (X ⁻¹' {m}) ∩ (Y ⁻¹' {m})
  have hU : {ω | X ω = Y ω} = ⋃ m, A m := by
    ext ω
    simp only [A, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨_, rfl, h.symm⟩, fun ⟨_, h, h'⟩ ↦ h.trans h'.symm⟩
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.1.symm.trans hb.1)
  have hm (m : β) : MeasurableSet (A m) :=
    (hX (measurableSet_singleton m)).inter (hY (measurableSet_singleton m))
  have he (m : β) : μ (A m) = (Fintype.card β : ENNReal)⁻¹ * (Fintype.card β : ENNReal)⁻¹ := by
    dsimp only [A]
    rw [hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
      (measurableSet_singleton _), huX, huY]
  rw [hU, measure_iUnion hd hm, tsum_fintype]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]

/-- Suppose `N ≥ 2` independent measurable draws take values in a nonempty finite reference
library of `M` valid canonical molecules with measurable singletons. If each draw gives every
singleton probability `1/M`, the completed uniqueness score is below one with probability at
least `1/M`. Only these `N` draws are needed, and `M ≥ N` is not required. -/
theorem prob_uniquenessScore_lt_one_uniform [Fintype β] [Nonempty β] [DecidableEq β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {N : ℕ} (hN : 2 ≤ N) {X : Fin N → Ω → β}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hu : ∀ i (m : β), μ (X i ⁻¹' {m}) = (Fintype.card β : ENNReal)⁻¹) :
    (Fintype.card β : ENNReal)⁻¹ ≤
      μ {ω | ∃ q < (1 : ℚ), uniquenessScore N some (List.ofFn fun i ↦ X i ω) = some q} := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hij : i ≠ j := Fin.ne_of_val_ne Nat.zero_ne_one
  rw [← prob_repeat_uniform (hX i) (hX j) (hi.indepFun hij) (hu i) (hu j)]
  apply measure_mono
  intro ω heq
  let ms := List.ofFn fun k ↦ X k ω
  have hl : ms.length = N := by simp [ms]
  have hlen : 0 < ms.length := by omega
  have hdup : ¬ms.Nodup := by
    intro hn
    have h := hn.getElem_inj_iff (i := 0) (j := 1) (hi := by omega) (hj := by omega)
    have h01 : ms[0] = ms[1] := by simpa [ms] using! heq
    exact Nat.zero_ne_one (h.mp h01)
  refine ⟨uniquenessFraction ms, lt_of_le_of_ne (uniquenessFraction_bounds ms).2
    (fun h ↦ hdup ((uniquenessFraction_eq_one_iff hlen).mp h)), ?_⟩
  change uniquenessScore N some ms = _
  have hpos : 0 < N := by omega
  simp only [uniquenessScore, List.filterMap_some, hl, hpos, le_refl, and_self, ↓reduceIte]
  rw [← hl, List.take_length]

end Completion

/-- If each draw repeats the same valid molecule, no finite prefix completes a novelty quota of
at least two. This holds pathwise, including when the repeated molecule was chosen at random. -/
theorem noveltyScore_replicate [DecidableEq β] (m : β) (T : Finset β) {N : ℕ} (hN : 2 ≤ N)
    (k : ℕ) : noveltyScore N some T (List.replicate k m) = none := by
  cases k with
  | zero => simp [noveltyScore, show N ≠ 0 by omega]
  | succ k =>
    simp [noveltyScore, distinct_length, List.toFinset_replicate_of_ne_zero (Nat.succ_ne_zero k),
      show ¬N ≤ 1 by omega]

end Domains.Chemistry.Cheminformatics.DistributionLearningScores
