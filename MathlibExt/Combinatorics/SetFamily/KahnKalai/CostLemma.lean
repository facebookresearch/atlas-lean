/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SetFamily.KahnKalai.Weight
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `q`-cost lemma

The key double-counting estimate of J. Park and H. T. Pham, *A proof of the Kahn–Kalai
conjecture* (arXiv:2203.17207v2), Lemma 2.1, in the form of B. Park and J. Vondrák,
*A simple proof of the non-uniform Kahn–Kalai conjecture* (arXiv:2306.12576v1), §2.1, Lemma 1,
for a single sampling probability: if `H` is `ℓ`-bounded and `W` is `p`-biased with
`p = 1 - (1 - q) ^ L`, the expected `q`-cost of the minimal fragments of size at least `m` is at
most `Pr[W contains a member of H] * ∑_{j = m}^{ℓ} C(ℓ, j) / L ^ j`.
-/

@[expose] public section

namespace KahnKalai

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Bernoulli-type bound: $L q (1 - q)^L \le 1 - (1 - q)^L$ for $q \in [0, 1]$. -/
private lemma natCast_mul_mul_one_sub_pow_le (L : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (L : ℝ) * q * (1 - q) ^ L ≤ 1 - (1 - q) ^ L := by
  have h1 : 1 + (L : ℝ) * q ≤ (1 + q) ^ L := one_add_mul_le_pow (by linarith) L
  have h2 : (1 - q) ^ L * (1 + q) ^ L ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : 0 ≤ (1 - q) ^ L := pow_nonneg (by linarith) L
  nlinarith [mul_le_mul_of_nonneg_left h1 h3]

/-- Removing `S ⊆ Z` from `Z` trades `|S|` factors `p` for `|S|` factors `1 - p`. -/
private lemma pow_card_mul_bweight_sdiff (p : ℝ) {S Z : Finset X} (hSZ : S ⊆ Z) :
    p ^ S.card * bweight p (Z \ S) = (1 - p) ^ S.card * bweight p Z := by
  have h1 := card_sdiff_add_card_eq_card hSZ
  have h2 := card_compl_add_card (Z \ S)
  have h3 := card_compl_add_card Z
  have h4 : (Z \ S)ᶜ.card = Zᶜ.card + S.card := by omega
  unfold bweight
  rw [h4, ← h1, pow_add, pow_add]
  ring

/-- The weight change from `Z \ S` to `Z` against `q ^ |S|`, for `p = 1 - (1 - q) ^ L`. -/
private lemma bweight_sdiff_mul_pow_le (L : ℕ) (hL : 1 ≤ L) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) {S Z : Finset X} (hSZ : S ⊆ Z) :
    bweight (1 - (1 - q) ^ L) (Z \ S) * q ^ S.card ≤
      bweight (1 - (1 - q) ^ L) Z * (1 / (L : ℝ)) ^ S.card := by
  have hqL0 : 0 ≤ (1 - q) ^ L := pow_nonneg (by linarith) L
  have hqL1 : (1 - q) ^ L < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  set p := 1 - (1 - q) ^ L with hp
  have hpos : 0 < p := by linarith
  have h1p : 1 - p = (1 - q) ^ L := by rw [hp]; ring
  have hkey : (1 - p) * q ≤ p * (1 / L) := by
    have := natCast_mul_mul_one_sub_pow_le L hq0.le hq1.le
    rw [h1p, mul_one_div, le_div_iff₀ hLpos]
    linarith
  have hw := pow_card_mul_bweight_sdiff p hSZ
  have hwZ : 0 ≤ bweight p Z := bweight_nonneg hpos.le (by linarith) Z
  refine le_of_mul_le_mul_left ?_ (pow_pos hpos S.card)
  calc p ^ S.card * (bweight p (Z \ S) * q ^ S.card)
      = bweight p Z * ((1 - p) * q) ^ S.card := by rw [← mul_assoc, hw, mul_pow]; ring
    _ ≤ bweight p Z * (p * (1 / L)) ^ S.card :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (by rw [h1p]; exact hqL0) hq0.le) hkey _) hwZ
    _ = p ^ S.card * (bweight p Z * (1 / (L : ℝ)) ^ S.card) := by rw [mul_pow]; ring

omit [Fintype X] [DecidableEq X] in
/-- The sum of `(1 / L) ^ |S|` over the subsets `S` of `T` with `m ≤ |S|`, for `|T| ≤ ℓ`. -/
private lemma sum_powerset_filter_le (L : ℕ) {ℓ m : ℕ} {T : Finset X} (hT : T.card ≤ ℓ) :
    ∑ S ∈ T.powerset with m ≤ S.card, (1 / (L : ℝ)) ^ S.card ≤
      ∑ j ∈ Icc m ℓ, (ℓ.choose j : ℝ) / (L : ℝ) ^ j := by
  have hr : (0 : ℝ) ≤ 1 / L := by positivity
  set f : ℕ → ℝ := fun j => if m ≤ j then (1 / (L : ℝ)) ^ j else 0 with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by simp only [hf]; split_ifs <;> positivity
  have e1 : ∑ S ∈ T.powerset with m ≤ S.card, (1 / (L : ℝ)) ^ S.card =
      ∑ S ∈ T.powerset, f S.card := by
    rw [sum_filter]
  have e2 : ∑ j ∈ Icc m ℓ, (ℓ.choose j : ℝ) / (L : ℝ) ^ j =
      ∑ j ∈ range (ℓ + 1), (ℓ.choose j : ℝ) * f j := by
    have : Icc m ℓ = (range (ℓ + 1)).filter (m ≤ ·) := by
      ext j; simp only [mem_Icc, mem_filter, mem_range]; omega
    rw [this, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    simp only [hf]
    split_ifs <;> simp [div_eq_mul_inv]
  rw [e1, e2, sum_powerset_apply_card]
  simp only [nsmul_eq_mul]
  calc ∑ j ∈ range (T.card + 1), (T.card.choose j : ℝ) * f j
      ≤ ∑ j ∈ range (T.card + 1), (ℓ.choose j : ℝ) * f j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.choose_le_choose j hT) (hf0 j)
    _ ≤ ∑ j ∈ range (ℓ + 1), (ℓ.choose j : ℝ) * f j :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (hf0 j)

/-- **The `q`-cost lemma** (Park–Vondrák, Lemma 1). Let $L \ge 1$ be a natural number,
$q \in (0, 1)$, $p = 1 - (1 - q)^L$, and let every member of $H$ have at most $\ell$ elements.
Then
$$\sum_W w_p(W)\, c_q(\mathcal L_m(H, W)) \le
  \Pr_p[W \supseteq S \text{ for some } S \in H] \sum_{j = m}^{\ell} \binom{\ell}{j} L^{-j}.$$ -/
theorem sum_bweight_mul_cost_largeFragments_le (L : ℕ) (hL : 1 ≤ L) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (ℓ m : ℕ) (H : Finset (Finset X)) (hH : ∀ S ∈ H, S.card ≤ ℓ) :
    ∑ W, bweight (1 - (1 - q) ^ L) W * cost q (largeFragments m H W) ≤
      upProb (1 - (1 - q) ^ L) H * ∑ j ∈ Icc m ℓ, (ℓ.choose j : ℝ) / (L : ℝ) ^ j := by
  have hqL0 : 0 ≤ (1 - q) ^ L := pow_nonneg (by linarith) L
  have hqL1 : (1 - q) ^ L < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  set p := 1 - (1 - q) ^ L with hp
  have hp0 : 0 ≤ p := by linarith
  have hp1 : p ≤ 1 := by linarith
  set B := ∑ j ∈ Icc m ℓ, (ℓ.choose j : ℝ) / (L : ℝ) ^ j with hB
  have hw : ∀ W : Finset X, 0 ≤ bweight p W := bweight_nonneg hp0 hp1
  -- `F W S`: the term of `S ∈ L_m(H, W)`; `G Z S`: the term of `Z = W ∪ S` after reindexing.
  set F : Finset X → Finset X → ℝ := fun W S =>
    if S ∈ largeFragments m H W then bweight p W * q ^ S.card else 0 with hF
  set G : Finset X → Finset X → ℝ := fun Z S =>
    if S ⊆ Z ∧ S ∈ largeFragments m H (Z \ S) then bweight p Z * (1 / (L : ℝ)) ^ S.card
    else 0 with hG
  have hG0 : ∀ Z S, 0 ≤ G Z S := fun Z S => by
    simp only [hG]; split_ifs
    · exact mul_nonneg (hw Z) (by positivity)
    · exact le_rfl
  -- Step 1: the large minimal fragments cover themselves.
  have hA : ∀ W, bweight p W * cost q (largeFragments m H W) ≤ ∑ S, F W S := by
    intro W
    have hc := cost_le_ecost (q := q)
      (fun S hS => ⟨S, hS, subset_rfl⟩ : IsCover (largeFragments m H W) (largeFragments m H W))
    calc bweight p W * cost q (largeFragments m H W)
        ≤ bweight p W * ecost q (largeFragments m H W) := mul_le_mul_of_nonneg_left hc (hw W)
      _ = ∑ S, F W S := by simp only [hF]; rw [sum_ite_mem, univ_inter, ecost, mul_sum]
  -- Step 2: reindex `W ↦ W ∪ S` for each fixed `S`.
  have hB' : ∀ S, ∑ W, F W S ≤ ∑ Z, G Z S := by
    intro S
    have e1 : ∑ W ∈ univ with Disjoint W S, F W S = ∑ W, F W S := by
      refine sum_filter_of_ne fun W _ hne => ?_
      by_contra hd
      refine hne ?_
      simp only [hF]
      rw [ite_eq_right]
      intro hS
      exact hd (disjoint_of_mem_fragments
        (mem_fragments_of_mem_minFragments (mem_minFragments_of_mem_largeFragments hS))).symm
    have e2 : ∑ W ∈ univ with Disjoint W S, F W S = ∑ Z ∈ univ with S ⊆ Z, F (Z \ S) S := by
      refine sum_nbij' (fun W => W ∪ S) (fun Z => Z \ S) ?_ ?_ ?_ ?_ ?_
      · intro W _; simp
      · intro Z _; simp [disjoint_sdiff_self_left]
      · intro W hW; simp only [mem_filter, mem_univ, true_and] at hW
        exact union_sdiff_cancel_right hW
      · intro Z hZ; simp only [mem_filter, mem_univ, true_and] at hZ
        exact sdiff_union_of_subset hZ
      · intro W hW; simp only [mem_filter, mem_univ, true_and] at hW
        rw [union_sdiff_cancel_right hW]
    rw [← e1, e2]
    calc ∑ Z ∈ univ with S ⊆ Z, F (Z \ S) S ≤ ∑ Z ∈ univ with S ⊆ Z, G Z S := by
          refine sum_le_sum fun Z hZ => ?_
          simp only [mem_filter, mem_univ, true_and] at hZ
          simp only [hF, hG]
          by_cases h : S ∈ largeFragments m H (Z \ S)
          · rw [ite_eq_left h, ite_eq_left ⟨hZ, h⟩]
            exact bweight_sdiff_mul_pow_le L hL hq0 hq1 hZ
          · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2)]
      _ ≤ ∑ Z, G Z S :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Z _ _ => hG0 Z S
  -- Steps 3–5: for fixed `Z`, every such `S` lies in a fixed member of `H` inside `Z`.
  have hC : ∀ Z, ∑ S, G Z S ≤ bweight p Z * ((if ∃ T ∈ H, T ⊆ Z then 1 else 0) * B) := by
    intro Z
    by_cases hZ : ∃ T ∈ H, T ⊆ Z
    · obtain ⟨T, hTH, hTZ⟩ := hZ
      rw [ite_eq_left ⟨T, hTH, hTZ⟩, one_mul]
      calc ∑ S, G Z S ≤ ∑ S, if S ∈ T.powerset.filter (m ≤ ·.card) then
              bweight p Z * (1 / (L : ℝ)) ^ S.card else 0 := by
            refine sum_le_sum fun S _ => ?_
            simp only [hG]
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso
              obtain ⟨hSZ, hS⟩ := h1
              refine h2 (mem_filter.2 ⟨mem_powerset.2 ?_, le_card_of_mem_largeFragments hS⟩)
              exact subset_of_mem_minFragments (mem_minFragments_of_mem_largeFragments hS) hTH
                (by rw [sdiff_union_of_subset hSZ]; exact hTZ)
            · exact mul_nonneg (hw Z) (by positivity)
            · exact le_rfl
        _ = bweight p Z * ∑ S ∈ T.powerset with m ≤ S.card, (1 / (L : ℝ)) ^ S.card := by
            rw [sum_ite_mem, univ_inter, mul_sum]
        _ ≤ bweight p Z * B :=
            mul_le_mul_of_nonneg_left (sum_powerset_filter_le L (hH T hTH)) (hw Z)
    · rw [ite_eq_right hZ, zero_mul, mul_zero]
      refine (sum_eq_zero fun S _ => ?_).le
      simp only [hG]
      rw [ite_eq_right]
      rintro ⟨hSZ, hS⟩
      obtain ⟨T, hTH, hT⟩ := mem_fragments.1
        (mem_fragments_of_mem_minFragments (mem_minFragments_of_mem_largeFragments hS))
      refine hZ ⟨T, hTH, ?_⟩
      calc T ⊆ (Z \ S) ∪ T := subset_union_right
        _ = (Z \ S) ∪ (T \ (Z \ S)) := union_sdiff_self_eq_union.symm
        _ = Z := by rw [hT, sdiff_union_of_subset hSZ]
  calc ∑ W, bweight p W * cost q (largeFragments m H W)
      ≤ ∑ W, ∑ S, F W S := sum_le_sum fun W _ => hA W
    _ = ∑ S, ∑ W, F W S := sum_comm
    _ ≤ ∑ S, ∑ Z, G Z S := sum_le_sum fun S _ => hB' S
    _ = ∑ Z, ∑ S, G Z S := sum_comm
    _ ≤ ∑ Z, bweight p Z * ((if ∃ T ∈ H, T ⊆ Z then 1 else 0) * B) :=
        sum_le_sum fun Z _ => hC Z
    _ = upProb p H * B := by
        rw [upProb_eq_sum, sum_mul]
        exact sum_congr rfl fun _ _ => by ring

end KahnKalai
