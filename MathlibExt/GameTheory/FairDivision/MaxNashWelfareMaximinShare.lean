/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.MaxNashWelfareEF1
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Maximum Nash welfare and the maximin share

For nonnegative additive valuations, every maximum Nash welfare allocation gives every agent at
least a `2 / (1 + √(4n - 3))` fraction of her maximin share, where `n` is the number of agents.
The maximum Nash welfare rule is main's `IsMaxNashWelfare`: the number of agents with positive
value is maximal and, subject to that, so is the product of their values.

## Main results

* `mul_maximinShare_le_value_of_isMaxNashWelfare`: the bound.

## Proof

Following Caragiannis et al. (Theorem 4.1 and Lemma 4.2), fix an agent `i` with positive value
`a = v_i(A_i)` and maximin share `μ > a`. For another agent `j`, let `g*` be the good of `j`'s
bundle most valuable to `i`. Envy-freeness up to one good bounds the rest of `j`'s bundle by `a`,
and moving first `g*`, then the rest of `j`'s bundle, from `j` to `i` bounds `v_i(g*)` times its
value by `a²`. Let `T` be the goods `g*` worth more than `μ` to `i`. At least `n - |T|` bundles
of a maximin partition of `i` avoid `T`, so `(n - |T|) μ ≤ v_i(M \ T)`; the source gets this
bound by letting the goods outside `T` become divisible. Bounding `v_i(M \ T)` bundle by bundle
gives `μ² ≤ μ a + (n - 1) a²`, so `μ ≤ a (1 + √(4n - 3)) / 2`.

An agent with no positive value has maximin share `0`: otherwise two goods that she values
positively are held by one positive agent, who can give her one of them and stay positive. The
goods of the agents with no positive value are worth nothing to a positive agent, who could
otherwise take them.

Main's `MaxNashWelfareSource` compares this rule with the source's two-stage rule: they differ
in both directions, and agree when some allocation gives every agent a positive value
(`isSourceMaxNashWelfareFor_univ_iff`).

## References

* I. Caragiannis, D. Kurokawa, H. Moulin, A. D. Procaccia, N. Shah and J. Wang, *The
  unreasonable fairness of maximum Nash welfare*, ACM Transactions on Economics and Computation
  7(3) (2019), Article 12 (the journal version on the authors' site, the version read); EC 2016.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace MathlibExt.GameTheory.FairDivision.Indivisible

variable {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]

/-! ### Maximin shares -/

-- An allocation all of whose bundles agent `i` values at least `t` gives `t ≤` her maximin share.
private theorem le_maximinShare_of_forall_le_bundleValue [Nonempty ι] (v : ι → γ → ℝ) (i : ι)
    (B : γ → ι) {t : ℝ} (h : ∀ k, t ≤ bundleValue v i (bundle B k)) : t ≤ maximinShare v i := by
  unfold maximinShare
  refine le_trans ?_ (le_max' _ _ (mem_image_of_mem _ (mem_univ B)))
  apply le_min'
  intro y hy
  obtain ⟨k, -, rfl⟩ := mem_image.mp hy
  exact h k

-- Some allocation gives agent `i` at least her maximin share in every bundle. It is private,
-- under its own name: `exists_forall_maximinShare_le` of #25761 states it and replaces this copy
-- once it merges.
private theorem exists_forall_maximinShare_le_bundleValue [Nonempty ι] (v : ι → γ → ℝ) (i : ι) :
    ∃ B : γ → ι, ∀ k, maximinShare v i ≤ bundleValue v i (bundle B k) := by
  have : Nonempty (γ → ι) := ⟨fun _ => Classical.choice inferInstance⟩
  unfold maximinShare
  obtain ⟨B, -, hB⟩ := mem_image.mp (max'_mem
    (univ.image fun B : γ → ι =>
      (univ.image fun k : ι => bundleValue v i (bundle B k)).min'
        (image_nonempty.mpr univ_nonempty))
    (image_nonempty.mpr univ_nonempty))
  refine ⟨B, fun k => ?_⟩
  rw [← hB]
  exact min'_le _ _ (mem_image_of_mem _ (mem_univ k))

-- With nonnegative values, maximin shares are nonnegative.
private theorem maximinShare_nonneg_of_nonneg [Nonempty ι] {v : ι → γ → ℝ}
    (hv : ∀ i g, 0 ≤ v i g) (i : ι) : 0 ≤ maximinShare v i :=
  le_maximinShare_of_forall_le_bundleValue v i (fun _ => i) fun _ =>
    sum_nonneg fun g _ => hv i g

-- At least `n - |T|` bundles of a maximin partition of agent `i` avoid the goods of `T`, so
-- `(n - |T|) μ_i` is at most her value for the other goods.
private theorem card_sub_card_mul_maximinShare_le [Nonempty ι] {v : ι → γ → ℝ}
    (hv : ∀ i g, 0 ≤ v i g) (i : ι) (T : Finset γ) :
    ((Fintype.card ι : ℝ) - #T) * maximinShare v i ≤ bundleValue v i (univ \ T) := by
  obtain ⟨B, hB⟩ := exists_forall_maximinShare_le_bundleValue v i
  have hμ := maximinShare_nonneg_of_nonneg hv i
  set K : Finset ι := T.image B
  have hK : #K ≤ #T := card_image_le
  have hdisj : (↑(univ \ K) : Set ι).PairwiseDisjoint (bundle B) := by
    intro k _ k' _ hkk'
    rw [Function.onFun, disjoint_left]
    intro g hg hg'
    simp only [bundle, mem_filter, mem_univ, true_and] at hg hg'
    exact hkk' (hg.symm.trans hg')
  have hsub : (univ \ K).biUnion (bundle B) ⊆ univ \ T := by
    intro g hg
    obtain ⟨k, hk, hgk⟩ := mem_biUnion.mp hg
    simp only [bundle, mem_filter, mem_univ, true_and] at hgk
    simp only [mem_sdiff, mem_univ, true_and] at hk ⊢
    intro hgT
    exact hk (hgk ▸ mem_image_of_mem B hgT)
  have h1 : ∑ k ∈ univ \ K, bundleValue v i (bundle B k) ≤ bundleValue v i (univ \ T) := by
    unfold bundleValue
    rw [← sum_biUnion hdisj]
    exact sum_le_sum_of_subset_of_nonneg hsub fun g _ _ => hv i g
  have h2 : ∑ _k ∈ univ \ K, maximinShare v i ≤ ∑ k ∈ univ \ K, bundleValue v i (bundle B k) :=
    sum_le_sum fun k _ => hB k
  have hcard : (#(univ \ K) : ℝ) = Fintype.card ι - #K := by
    rw [card_sdiff_of_subset (subset_univ K), card_univ,
      Nat.cast_sub (card_le_univ K)]
  rw [sum_const, nsmul_eq_mul, hcard] at h2
  have hKr : (#K : ℝ) ≤ #T := by exact_mod_cast hK
  have h3 : ((Fintype.card ι : ℝ) - #T) * maximinShare v i ≤
      ((Fintype.card ι : ℝ) - #K) * maximinShare v i :=
    mul_le_mul_of_nonneg_right (by linarith) hμ
  linarith

/-! ### Moving goods between agents -/

omit [Fintype ι] [DecidableEq γ] in
private theorem mem_bundle_iff_eq (A : γ → ι) (k : ι) (g : γ) : g ∈ bundle A k ↔ A g = k := by
  simp [bundle]

-- The allocation `A` with the goods of `U` moved to agent `i`.
private def moveTo (A : γ → ι) (U : Finset γ) (i : ι) : γ → ι :=
  fun g => if g ∈ U then i else A g

omit [Fintype ι] in
private theorem mem_bundle_moveTo (A : γ → ι) (U : Finset γ) (i k : ι) (g : γ) :
    g ∈ bundle (moveTo A U i) k ↔ (g ∈ U ∧ i = k) ∨ (g ∉ U ∧ A g = k) := by
  rw [mem_bundle_iff_eq]
  unfold moveTo
  by_cases hg : g ∈ U <;> simp [hg]

omit [Fintype ι] in
-- Moving the goods `U` of agent `k` to another agent `i` adds their value to `i`'s bundle.
private theorem value_moveTo_self (v : ι → γ → ℝ) (A : γ → ι) {U : Finset γ} {i k : ι}
    (hik : i ≠ k) (hU : U ⊆ bundle A k) :
    value v (moveTo A U i) i = value v A i + bundleValue v i U := by
  have hset : bundle (moveTo A U i) i = bundle A i ∪ U := by
    ext g
    rw [mem_bundle_moveTo, mem_union, mem_bundle_iff_eq]
    constructor
    · rintro (⟨hg, -⟩ | ⟨-, hg⟩)
      · exact Or.inr hg
      · exact Or.inl hg
    · rintro (hg | hg)
      · by_cases hgU : g ∈ U
        · exact Or.inl ⟨hgU, rfl⟩
        · exact Or.inr ⟨hgU, hg⟩
      · exact Or.inl ⟨hg, rfl⟩
  have hdisj : Disjoint (bundle A i) U := by
    rw [disjoint_left]
    intro g hgi hgU
    exact hik (((mem_bundle_iff_eq A i g).mp hgi).symm.trans
      ((mem_bundle_iff_eq A k g).mp (hU hgU)))
  unfold value bundleValue
  rw [hset, sum_union hdisj]

omit [Fintype ι] in
-- Moving the goods `U` of agent `k` to another agent takes their value from `k`'s bundle.
private theorem value_moveTo_owner (v : ι → γ → ℝ) (A : γ → ι) {U : Finset γ} {i k : ι}
    (hik : i ≠ k) (hU : U ⊆ bundle A k) :
    value v (moveTo A U i) k = value v A k - bundleValue v k U := by
  have hset : bundle (moveTo A U i) k = bundle A k \ U := by
    ext g
    rw [mem_bundle_moveTo, mem_sdiff, mem_bundle_iff_eq]
    constructor
    · rintro (⟨-, h⟩ | ⟨hgU, hg⟩)
      · exact absurd h hik
      · exact ⟨hg, hgU⟩
    · rintro ⟨hg, hgU⟩
      exact Or.inr ⟨hgU, hg⟩
  unfold value bundleValue
  rw [hset, sum_sdiff_eq_sub hU]

omit [Fintype ι] in
-- Moving the goods `U` of agent `k` to agent `i` leaves the other agents' bundles alone.
private theorem value_moveTo_other (v : ι → γ → ℝ) (A : γ → ι) {U : Finset γ} {i k l : ι}
    (hU : U ⊆ bundle A k) (hli : l ≠ i) (hlk : l ≠ k) :
    value v (moveTo A U i) l = value v A l := by
  have hset : bundle (moveTo A U i) l = bundle A l := by
    ext g
    rw [mem_bundle_moveTo, mem_bundle_iff_eq]
    constructor
    · rintro (⟨-, h⟩ | ⟨-, hg⟩)
      · exact absurd h.symm hli
      · exact hg
    · intro hg
      have hgU : g ∉ U := fun h => hlk (hg.symm.trans ((mem_bundle_iff_eq A k g).mp (hU h)))
      exact Or.inr ⟨hgU, hg⟩
  unfold value
  rw [hset]

omit [DecidableEq γ] in
-- At a maximum Nash welfare allocation `A`, an allocation `B` with the same positive agents
-- whose values differ from those of `A` only on a set `D` of them has no larger product on `D`.
private theorem prod_le_of_isMaxNashWelfare {v : ι → γ → ℝ} {A B : γ → ι}
    (hA : IsMaxNashWelfare v A) (hpos : positiveAgents v B = positiveAgents v A) {D : Finset ι}
    (hD : D ⊆ positiveAgents v A)
    (hsame : ∀ l ∈ positiveAgents v A, l ∉ D → value v B l = value v A l) :
    ∏ l ∈ D, value v B l ≤ ∏ l ∈ D, value v A l := by
  have hW := (hA B).2 (by rw [hpos])
  unfold positiveWelfare at hW
  rw [hpos, ← prod_sdiff hD, ← prod_sdiff hD (f := fun l => value v A l)] at hW
  have hR : ∏ l ∈ positiveAgents v A \ D, value v B l =
      ∏ l ∈ positiveAgents v A \ D, value v A l :=
    prod_congr rfl fun l hl => hsame l (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2
  have hRpos : 0 < ∏ l ∈ positiveAgents v A \ D, value v A l :=
    prod_pos fun l hl => (mem_positiveAgents v A l).mp (mem_sdiff.mp hl).1
  rw [hR] at hW
  exact le_of_mul_le_mul_left hW hRpos

-- At a maximum Nash welfare allocation, moving goods `U` of agent `k` to a positive agent `i`,
-- when `k` stays positive, does not raise the product of their values.
omit [DecidableEq γ] in
private theorem mul_le_of_moveTo {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {A : γ → ι}
    (hA : IsMaxNashWelfare v A) {U : Finset γ} {i k : ι} (hik : i ≠ k) (hU : U ⊆ bundle A k)
    (hi : 0 < value v A i) (hk : 0 < value v A k - bundleValue v k U) :
    (value v A i + bundleValue v i U) * (value v A k - bundleValue v k U) ≤
      value v A i * value v A k := by
  classical
  have hUi : 0 ≤ bundleValue v i U := sum_nonneg fun g _ => hv i g
  have hUk : 0 ≤ bundleValue v k U := sum_nonneg fun g _ => hv k g
  have hkpos : 0 < value v A k := by linarith
  have hpos : positiveAgents v (moveTo A U i) = positiveAgents v A := by
    ext l
    rw [mem_positiveAgents, mem_positiveAgents]
    by_cases hli : l = i
    · rw [hli, value_moveTo_self v A hik hU]
      exact ⟨fun _ => hi, fun _ => by linarith⟩
    · by_cases hlk : l = k
      · rw [hlk, value_moveTo_owner v A hik hU]
        exact ⟨fun _ => hkpos, fun _ => hk⟩
      · rw [value_moveTo_other v A hU hli hlk]
  have hD : ({i, k} : Finset ι) ⊆ positiveAgents v A := by
    intro l hl
    rw [mem_insert, mem_singleton] at hl
    rw [mem_positiveAgents]
    rcases hl with hl | hl
    · rw [hl]; exact hi
    · rw [hl]; exact hkpos
  have h := prod_le_of_isMaxNashWelfare hA hpos hD fun l _ hl => by
    rw [mem_insert, mem_singleton, not_or] at hl
    exact value_moveTo_other v A hU hl.1 hl.2
  rwa [prod_pair hik, prod_pair hik, value_moveTo_self v A hik hU,
    value_moveTo_owner v A hik hU] at h

-- At a maximum Nash welfare allocation, the goods of an agent `k` with no positive value are
-- worth nothing to a positive agent `i`, who could otherwise take them.
omit [DecidableEq γ] in
private theorem bundleValue_nonpos_of_moveTo {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g)
    {A : γ → ι} (hA : IsMaxNashWelfare v A) {U : Finset γ} {i k : ι} (hik : i ≠ k)
    (hU : U ⊆ bundle A k) (hi : 0 < value v A i) (hk : value v A k ≤ 0) :
    bundleValue v i U ≤ 0 := by
  classical
  have hUi : 0 ≤ bundleValue v i U := sum_nonneg fun g _ => hv i g
  have hUk : 0 ≤ bundleValue v k U := sum_nonneg fun g _ => hv k g
  have hpos : positiveAgents v (moveTo A U i) = positiveAgents v A := by
    ext l
    rw [mem_positiveAgents, mem_positiveAgents]
    by_cases hli : l = i
    · rw [hli, value_moveTo_self v A hik hU]
      exact ⟨fun _ => hi, fun _ => by linarith⟩
    · by_cases hlk : l = k
      · rw [hlk, value_moveTo_owner v A hik hU]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
      · rw [value_moveTo_other v A hU hli hlk]
  have hD : ({i} : Finset ι) ⊆ positiveAgents v A := by
    rw [singleton_subset_iff, mem_positiveAgents]
    exact hi
  have h := prod_le_of_isMaxNashWelfare hA hpos hD fun l hlS hl => by
    rw [mem_singleton] at hl
    have hlk : l ≠ k := by
      rintro rfl
      rw [mem_positiveAgents] at hlS
      linarith
    exact value_moveTo_other v A hU hl hlk
  rw [prod_singleton, prod_singleton, value_moveTo_self v A hik hU] at h
  linarith

-- At a maximum Nash welfare allocation, moving goods `U` of agent `k` to an agent `i` with no
-- positive value cannot make `i` positive while `k`, if positive, stays positive.
omit [DecidableEq γ] in
private theorem false_of_moveTo {v : ι → γ → ℝ} {A : γ → ι} (hA : IsMaxNashWelfare v A)
    {U : Finset γ} {i k : ι} (hik : i ≠ k) (hU : U ⊆ bundle A k) (hi : value v A i ≤ 0)
    (hiU : 0 < value v A i + bundleValue v i U)
    (hk : 0 < value v A k → 0 < value v A k - bundleValue v k U) : False := by
  classical
  have hsub : insert i (positiveAgents v A) ⊆ positiveAgents v (moveTo A U i) := by
    intro l hl
    rw [mem_insert] at hl
    rw [mem_positiveAgents]
    rcases hl with hl | hl
    · rw [hl, value_moveTo_self v A hik hU]
      exact hiU
    · rw [mem_positiveAgents] at hl
      by_cases hlk : l = k
      · rw [hlk] at hl ⊢
        rw [value_moveTo_owner v A hik hU]
        exact hk hl
      · have hli : l ≠ i := by
          rintro rfl
          linarith
        rw [value_moveTo_other v A hU hli hlk]
        exact hl
  have hni : i ∉ positiveAgents v A := by
    rw [mem_positiveAgents]
    linarith
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hni] at hcard
  have := (hA (moveTo A U i)).1
  omega

/-! ### The bound -/

-- Lemma 4.2 of the source: let agent `i` have positive value at a maximum Nash welfare
-- allocation, and let `g` be a good of another agent `j`'s bundle of greatest value to `i`.
-- Then the rest of `j`'s bundle is worth at most `i`'s value to `i`, and `v i g` times its value
-- is at most the square of `i`'s value.
private theorem rest_le_of_isMaxNashWelfare {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g)
    {A : γ → ι} (hA : IsMaxNashWelfare v A) {i j : ι} (hij : i ≠ j) (hi : 0 < value v A i)
    {g : γ} (hg : g ∈ bundle A j) (hmax : ∀ g' ∈ bundle A j, v i g' ≤ v i g) :
    bundleValue v i ((bundle A j).erase g) ≤ value v A i ∧
      v i g * bundleValue v i ((bundle A j).erase g) ≤ value v A i ^ 2 := by
  have hr : bundleValue v i ((bundle A j).erase g) = bundleValue v i (bundle A j) - v i g :=
    sum_erase_eq_sub hg
  have hr0 : 0 ≤ bundleValue v i ((bundle A j).erase g) := sum_nonneg fun g _ => hv i g
  refine ⟨?_, ?_⟩
  · obtain ⟨g', hg', h'⟩ := isEF1_of_isMaxNashWelfare hv hA i j ⟨g, hg⟩
    have h1 : bundleValue v i ((bundle A j).erase g') = bundleValue v i (bundle A j) - v i g' :=
      sum_erase_eq_sub hg'
    have h2 := hmax g' hg'
    linarith
  · rcases (hv i g).lt_or_eq with hy | hy
    swap
    · rw [← hy, zero_mul]
      positivity
    have hjpos : 0 < value v A j := by
      by_contra hj
      have h1 := bundleValue_nonpos_of_moveTo hv hA hij (subset_refl (bundle A j)) hi
        (not_lt.mp hj)
      have h2 : v i g ≤ bundleValue v i (bundle A j) := single_le_sum (fun g _ => hv i g) hg
      linarith
    have hVz : value v A j - v j g = bundleValue v j ((bundle A j).erase g) :=
      (sum_erase_eq_sub hg).symm
    have hVz0 : 0 ≤ value v A j - v j g := by
      rw [hVz]
      exact sum_nonneg fun g _ => hv j g
    have hE1 : (value v A i + v i g) * (value v A j - v j g) ≤ value v A i * value v A j := by
      rcases hVz0.lt_or_eq with h | h
      · exact exchange_le hA hv hg hij hi h
      · rw [← h, mul_zero]
        positivity
    have hz : 0 < v j g := by nlinarith
    have hkeep : 0 < value v A j - bundleValue v j ((bundle A j).erase g) := by
      rw [← hVz]
      linarith
    have hE2 := mul_le_of_moveTo hv hA hij (erase_subset g (bundle A j)) hi hkeep
    rw [← hVz] at hE2
    have h1 : bundleValue v i ((bundle A j).erase g) * v j g ≤
        value v A i * (value v A j - v j g) := by nlinarith
    have h2 : v i g * (value v A j - v j g) ≤ value v A i * v j g := by nlinarith
    have h3 : v i g * bundleValue v i ((bundle A j).erase g) * v j g ≤
        value v A i ^ 2 * v j g := by nlinarith
    exact le_of_mul_le_mul_right h3 hz

-- At a maximum Nash welfare allocation, an agent with no positive value has maximin share at
-- most `0`.
private theorem maximinShare_nonpos_of_isMaxNashWelfare [Nonempty ι] {v : ι → γ → ℝ}
    (hv : ∀ i g, 0 ≤ v i g) {A : γ → ι} (hA : IsMaxNashWelfare v A) {i : ι}
    (hi : value v A i ≤ 0) : maximinShare v i ≤ 0 := by
  by_contra hμ
  push Not at hμ
  obtain ⟨B, hB⟩ := exists_forall_maximinShare_le_bundleValue v i
  have hex : ∀ k, ∃ h ∈ bundle B k, 0 < v i h := by
    intro k
    by_contra hcon
    push Not at hcon
    have : bundleValue v i (bundle B k) ≤ 0 := sum_nonpos hcon
    linarith [hB k]
  choose h hhB hhpos using hex
  have hval0 : 0 ≤ value v A i := sum_nonneg fun g _ => hv i g
  -- the holder of a good that `i` values positively is positive
  have hholder : ∀ g, 0 < v i g → 0 < value v A (A g) := by
    intro g hg
    by_contra hcon
    push Not at hcon
    by_cases hgi : A g = i
    · have : v i g ≤ value v A i :=
        single_le_sum (fun x _ => hv i x) ((mem_bundle_iff_eq A i g).mpr hgi)
      linarith
    · have hU : ({g} : Finset γ) ⊆ bundle A (A g) := by
        rw [singleton_subset_iff, mem_bundle_iff_eq]
      exact false_of_moveTo hA (Ne.symm hgi) hU hi
        (by rw [bundleValue_singleton]; linarith) fun h => absurd h (not_lt.mpr hcon)
  have hmaps : ∀ k ∈ (univ : Finset ι), A (h k) ∈ positiveAgents v A := fun k _ =>
    (mem_positiveAgents v A _).mpr (hholder _ (hhpos k))
  have hni : i ∉ positiveAgents v A := by
    rw [mem_positiveAgents]
    linarith
  have hcard : #(positiveAgents v A) < #(univ : Finset ι) :=
    card_lt_card ⟨subset_univ _, fun hsub => hni (hsub (mem_univ i))⟩
  obtain ⟨k, -, k', -, hkk', hAk⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hhne : h k ≠ h k' := by
    intro heq
    apply hkk'
    have h1 := (mem_bundle_iff_eq B k (h k)).mp (hhB k)
    have h2 := (mem_bundle_iff_eq B k' (h k')).mp (hhB k')
    rw [← h1, ← h2, heq]
  have hj : 0 < value v A (A (h k)) := hholder _ (hhpos k)
  have hkj : h k ∈ bundle A (A (h k)) := (mem_bundle_iff_eq A _ _).mpr rfl
  have hk'j : h k' ∈ bundle A (A (h k)) := (mem_bundle_iff_eq A _ _).mpr hAk.symm
  have htwo : v (A (h k)) (h k) + v (A (h k)) (h k') ≤ value v A (A (h k)) := by
    have hsub : ({h k, h k'} : Finset γ) ⊆ bundle A (A (h k)) := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx <;> rw [hx] <;> assumption
    have := sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hv (A (h k)) x
    rwa [sum_pair hhne] at this
  have hij : i ≠ A (h k) := fun hEq => hni (hEq ▸ (mem_positiveAgents v A _).mpr hj)
  rcases lt_or_ge 0 (value v A (A (h k)) - v (A (h k)) (h k)) with hpos | hpos
  · exact false_of_moveTo hA hij (singleton_subset_iff.mpr hkj) hi
      (by rw [bundleValue_singleton]; linarith [hhpos k])
      fun _ => by rw [bundleValue_singleton]; exact hpos
  · have hpos' : 0 < value v A (A (h k)) - v (A (h k)) (h k') := by
      linarith [hv (A (h k)) (h k)]
    exact false_of_moveTo hA hij (singleton_subset_iff.mpr hk'j) hi
      (by rw [bundleValue_singleton]; linarith [hhpos k'])
      fun _ => by rw [bundleValue_singleton]; exact hpos'

-- For a positive agent `i` with value `a` and maximin share `μ`, `μ² ≤ μ a + (n - 1) a²`.
private theorem sq_maximinShare_le_of_isMaxNashWelfare [Nonempty ι] {v : ι → γ → ℝ}
    (hv : ∀ i g, 0 ≤ v i g) {A : γ → ι} (hA : IsMaxNashWelfare v A) {i : ι}
    (hi : 0 < value v A i) :
    maximinShare v i ^ 2 ≤
      maximinShare v i * value v A i + ((Fintype.card ι : ℝ) - 1) * value v A i ^ 2 := by
  have hμ0 := maximinShare_nonneg_of_nonneg hv i
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rcases le_or_gt (maximinShare v i) (value v A i) with hle | hlt
  · nlinarith
  -- a good of `i`'s bundle, to complete the choice of the goods `gstar`
  obtain ⟨g0, -⟩ : (bundle A i).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : value v A i = 0 := by
      unfold value bundleValue
      rw [h, sum_empty]
    linarith
  have hmaxex : ∀ j, (bundle A j).Nonempty →
      ∃ g ∈ bundle A j, ∀ g' ∈ bundle A j, v i g' ≤ v i g :=
    fun j hj => exists_max_image _ _ hj
  classical
  let gstar : ι → γ := fun j =>
    if hj : (bundle A j).Nonempty then Classical.choose (hmaxex j hj) else g0
  have hgstar : ∀ j, (bundle A j).Nonempty →
      gstar j ∈ bundle A j ∧ ∀ g' ∈ bundle A j, v i g' ≤ v i (gstar j) := by
    intro j hj
    simp only [gstar, hj, ↓reduceDIte]
    exact Classical.choose_spec (hmaxex j hj)
  set μ := maximinShare v i with hμdef
  set a := value v A i with hadef
  let J : Finset ι := univ.filter fun j => j ≠ i ∧ (bundle A j).Nonempty ∧ μ < v i (gstar j)
  let T : Finset γ := J.image gstar
  have hTJ : #T ≤ #J := card_image_le
  have hJsub : J ⊆ univ.erase i := by
    intro j hj
    simp only [J, mem_filter, mem_univ, true_and] at hj
    exact mem_erase.mpr ⟨hj.1, mem_univ j⟩
  have hJcard : #J ≤ Fintype.card ι - 1 := by
    have := card_le_card hJsub
    rwa [card_erase_of_mem (mem_univ i), card_univ] at this
  -- `b k`: the value to `i` of the goods of `k`'s bundle outside `T`
  let b : ι → ℝ := fun k => ∑ g ∈ (univ \ T).filter (fun g => A g = k), v i g
  have hb_le : ∀ k, b k ≤ bundleValue v i (bundle A k) := by
    intro k
    refine sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => hv i g
    intro g hg
    rw [mem_filter] at hg
    exact (mem_bundle_iff_eq A k g).mpr hg.2
  have hb_i : b i ≤ a := hb_le i
  have hb_J : ∀ k ∈ J, μ * b k ≤ a ^ 2 := by
    intro k hk
    have hk' := hk
    simp only [J, mem_filter, mem_univ, true_and] at hk'
    obtain ⟨hki, hne, hlt'⟩ := hk'
    obtain ⟨hgk, hmax⟩ := hgstar k hne
    obtain ⟨-, hyr⟩ := rest_le_of_isMaxNashWelfare hv hA (Ne.symm hki) hi hgk hmax
    have hsub : b k ≤ bundleValue v i ((bundle A k).erase (gstar k)) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => hv i g
      intro g hg
      rw [mem_filter, mem_sdiff] at hg
      refine mem_erase.mpr ⟨?_, (mem_bundle_iff_eq A k g).mpr hg.2⟩
      rintro rfl
      exact hg.1.2 (mem_image_of_mem gstar hk)
    have hb0 : 0 ≤ b k := sum_nonneg fun g _ => hv i g
    have hr0 : 0 ≤ bundleValue v i ((bundle A k).erase (gstar k)) :=
      sum_nonneg fun g _ => hv i g
    nlinarith
  have hb_R : ∀ k, k ≠ i → k ∉ J → μ * b k ≤ μ ^ 2 + a ^ 2 := by
    intro k hki hkJ
    have hb0 : 0 ≤ b k := sum_nonneg fun g _ => hv i g
    rcases (bundle A k).eq_empty_or_nonempty with hemp | hne
    · have : b k ≤ 0 := by
        have h := hb_le k
        rwa [hemp, bundleValue_empty] at h
      nlinarith
    obtain ⟨hgk, hmax⟩ := hgstar k hne
    have hy : v i (gstar k) ≤ μ := by
      by_contra hcon
      exact hkJ (by simp only [J, mem_filter, mem_univ, true_and]; exact ⟨hki, hne, not_le.mp hcon⟩)
    obtain ⟨hr, hyr⟩ := rest_le_of_isMaxNashWelfare hv hA (Ne.symm hki) hi hgk hmax
    have hsplit : bundleValue v i (bundle A k) =
        v i (gstar k) + bundleValue v i ((bundle A k).erase (gstar k)) := by
      have h := (sum_erase_eq_sub (f := fun g => v i g) hgk).symm
      unfold bundleValue at h ⊢
      linarith
    have hbk := hb_le k
    rw [hsplit] at hbk
    have hy0 := hv i (gstar k)
    have hr0 : 0 ≤ bundleValue v i ((bundle A k).erase (gstar k)) :=
      sum_nonneg fun g _ => hv i g
    rcases le_or_gt (v i (gstar k)) a with hya | hya
    · nlinarith [sq_nonneg (μ - a)]
    · have h_a := mul_le_mul_of_nonneg_left hbk (mul_nonneg hy0 hμ0)
      have h_b := mul_le_mul_of_nonneg_left hyr hμ0
      have h_c : 0 ≤ (μ - v i (gstar k)) * (μ * v i (gstar k) - a * a) :=
        mul_nonneg (sub_nonneg.mpr hy)
          (sub_nonneg.mpr (mul_le_mul hlt.le hya.le (by linarith) hμ0))
      have key : v i (gstar k) * (μ * b k) ≤ v i (gstar k) * (μ ^ 2 + a ^ 2) := by
        nlinarith
      exact le_of_mul_le_mul_left key (by linarith)
  -- sum over the agents
  have hdecomp : bundleValue v i (univ \ T) = ∑ k, b k := (sum_fiberwise (univ \ T) A _).symm
  have hsum : ∑ k, b k = b i + ∑ k ∈ J, b k + ∑ k ∈ univ.erase i \ J, b k := by
    rw [← add_sum_erase _ _ (mem_univ i), ← sum_sdiff hJsub]
    ring
  have hJ_sum : μ * ∑ k ∈ J, b k ≤ #J * a ^ 2 := by
    rw [mul_sum]
    have := sum_le_sum hb_J
    rwa [sum_const, nsmul_eq_mul] at this
  have hR_sum : μ * ∑ k ∈ univ.erase i \ J, b k ≤ #(univ.erase i \ J) * (μ ^ 2 + a ^ 2) := by
    rw [mul_sum]
    have : ∑ k ∈ univ.erase i \ J, μ * b k ≤ ∑ _k ∈ univ.erase i \ J, (μ ^ 2 + a ^ 2) :=
      sum_le_sum fun k hk => hb_R k (mem_erase.mp (mem_sdiff.mp hk).1).1 (mem_sdiff.mp hk).2
    rwa [sum_const, nsmul_eq_mul] at this
  have hRcard : (#(univ.erase i \ J) : ℝ) = (Fintype.card ι : ℝ) - 1 - #J := by
    rw [card_sdiff_of_subset hJsub, card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub hJcard, Nat.cast_sub (by exact_mod_cast hn)]
    simp
  have hcount := card_sub_card_mul_maximinShare_le hv i T
  have hTJr : (#T : ℝ) ≤ #J := by exact_mod_cast hTJ
  rw [hdecomp, hsum] at hcount
  rw [hRcard] at hR_sum
  have hJn : (#J : ℝ) ≤ Fintype.card ι - 1 := by
    have := (Nat.cast_le (α := ℝ)).mpr hJcard
    rwa [Nat.cast_sub (by exact_mod_cast hn), Nat.cast_one] at this
  have hμpos : 0 < μ := by linarith
  have h1 : ((Fintype.card ι : ℝ) - #J) * μ ≤ ((Fintype.card ι : ℝ) - #T) * μ :=
    mul_le_mul_of_nonneg_right (by linarith) hμ0
  have h2 : ((Fintype.card ι : ℝ) - #J) * μ * μ ≤
      μ * a + #J * a ^ 2 + ((Fintype.card ι : ℝ) - 1 - #J) * (μ ^ 2 + a ^ 2) := by
    have h3 := mul_le_mul_of_nonneg_right (h1.trans hcount) hμ0
    nlinarith
  nlinarith

/-- **Maximum Nash welfare guarantees a $2/(1 + \sqrt{4n - 3})$ fraction of the maximin share.**
Let the agents form a nonempty finite set $N$ of $n$ agents and the goods a finite set $M$, and
let agent $i$ value a bundle $S$ at $v_i(S) = \sum_{g \in S} v_i(g)$, with $v_i(g) \ge 0$. Let
$\mu_i$ be agent $i$'s maximin share: the maximum, over all allocations of the goods to the $n$
agents, of the smallest value $v_i(S)$ of a bundle $S$ of the allocation. Let $A$ be a maximum
Nash welfare allocation: no allocation gives more agents a positive value, and no allocation that
gives as many agents a positive value gives them a larger product of their values. Then
$$v_i(A_i) \ge \frac{2}{1 + \sqrt{4n - 3}}\,\mu_i \quad \text{for every agent } i.$$

Source's version: Caragiannis et al. state the bound for their maximum Nash welfare solution,
which first chooses a largest set $S$ of agents that some allocation makes simultaneously
positive, and then an allocation of all the goods to the agents of $S$ with the largest product
of their values (Definition 3.1 and Algorithm 1). The rule here instead compares the products of
all allocations with as many positive agents, whichever agents these are; the two rules differ,
in both directions. Derived here: the bound for this rule. As in the
source, an agent with no positive value has maximin share $0$; the goods of the agents with no
positive value are worth nothing to a positive agent, who could otherwise take them, which the
source's rule need not show, since it gives these agents no goods.

Source: I. Caragiannis, D. Kurokawa, H. Moulin, A. D. Procaccia, N. Shah and J. Wang, *The
unreasonable fairness of maximum Nash welfare*, ACM Transactions on Economics and Computation
7(3) (2019), Article 12, Theorem 4.1 and its proof, and Lemma 4.2 (the journal version on the
authors' site, the version read); EC 2016. -/
theorem mul_maximinShare_le_value_of_isMaxNashWelfare [Nonempty ι] {v : ι → γ → ℝ}
    (hv : ∀ i g, 0 ≤ v i g) {A : γ → ι} (hA : IsMaxNashWelfare v A) (i : ι) :
    2 / (1 + √(4 * (Fintype.card ι : ℝ) - 3)) * maximinShare v i ≤ value v A i := by
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs0 : 0 ≤ √(4 * (Fintype.card ι : ℝ) - 3) := Real.sqrt_nonneg _
  have hss : √(4 * (Fintype.card ι : ℝ) - 3) ^ 2 = 4 * (Fintype.card ι : ℝ) - 3 :=
    Real.sq_sqrt (by linarith)
  have hval0 : 0 ≤ value v A i := sum_nonneg fun g _ => hv i g
  have hden : 0 < 1 + √(4 * (Fintype.card ι : ℝ) - 3) := by linarith
  rcases le_or_gt (value v A i) 0 with hi | hi
  · have hμ := maximinShare_nonpos_of_isMaxNashWelfare hv hA hi
    have : 2 / (1 + √(4 * (Fintype.card ι : ℝ) - 3)) * maximinShare v i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hμ
    linarith
  · have hq := sq_maximinShare_le_of_isMaxNashWelfare hv hA hi
    have hμ0 := maximinShare_nonneg_of_nonneg hv i
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    by_contra hcon
    push Not at hcon
    have hlt : value v A i * √(4 * (Fintype.card ι : ℝ) - 3) <
        2 * maximinShare v i - value v A i := by linarith
    have hsq := mul_self_lt_mul_self (by positivity) hlt
    have hexp : value v A i * √(4 * (Fintype.card ι : ℝ) - 3) *
        (value v A i * √(4 * (Fintype.card ι : ℝ) - 3)) =
        value v A i ^ 2 * (4 * (Fintype.card ι : ℝ) - 3) := by
      calc _ = value v A i ^ 2 * √(4 * (Fintype.card ι : ℝ) - 3) ^ 2 := by ring
        _ = _ := by rw [hss]
    nlinarith

end MathlibExt.GameTheory.FairDivision.Indivisible
