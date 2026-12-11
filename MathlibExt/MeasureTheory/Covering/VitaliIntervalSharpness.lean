/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Disjoint
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Set.Pairwise.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sharpness of interval dilations in the finite Vitali lemma

Two nearly touching unit-radius intervals force enlargement factors arbitrarily close to three.
For a fixed overlapping pair, one can calculate the successful factors exactly.
-/

public section

open Set

namespace Real

local notation "I" => (fun x r : ℝ ↦ Ioo (x - r) (x + r))

private lemma centered_subset {x y r R : ℝ} (hr : 0 < r) :
    I x r ⊆ I y R ↔ |x - y| + r ≤ R := by
  rw [Ioo_subset_Ioo_iff (by linarith)]
  conv_rhs => rw [← le_sub_iff_add_le, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private lemma covered_by_one {ι : Type*} {J : Finset ι} {A B : ι → Set ℝ} {j : ι}
    (hJ : ∀ i ∈ J, i = j) (h : ⋃ i, A i ⊆ ⋃ i ∈ J, B i) (i : ι) : A i ⊆ B j := by
  apply (subset_iUnion A i).trans (h.trans ?_)
  exact iUnion₂_subset fun k hk ↦ (hJ k hk) ▸ Subset.rfl

/-- **Enlargement factors for two overlapping intervals.**
Let $I_i=(x_i-r_i,x_i+r_i)$ for $i=0,1$, with $0<r_0\le r_1$ and
$|x_0-x_1|<r_0+r_1$. For $k\in\mathbb R$, replace a selected interval by
$(x_i-kr_i,x_i+kr_i)$. Some pairwise disjoint selection covers $I_0\cup I_1$ after this
replacement exactly when $k\ge1$ and $|x_0-x_1|+r_0\le k r_1$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §4A, 4.2 and 4.4,
p. 103, and Exercise 4, p. 106, https://measure.axler.net/; the two-interval criterion is
derived here. -/
theorem two_interval_vitali_dilation_iff (x r : Fin 2 → ℝ) (k : ℝ) (hr : 0 < r 0)
    (hs : r 0 ≤ r 1) (hov : |x 0 - x 1| < r 0 + r 1) :
    (∃ J : Finset (Fin 2), (J : Set (Fin 2)).PairwiseDisjoint (fun i ↦ I (x i) (r i)) ∧
      ⋃ i, I (x i) (r i) ⊆ ⋃ j ∈ J, I (x j) (k * r j)) ↔
      1 ≤ k ∧ |x 0 - x 1| + r 0 ≤ k * r 1 := by
  have hr' := hr.trans_le hs
  have hover : ¬Disjoint (I (x 0) (r 0)) (I (x 1) (r 1)) := by
    rw [Ioo_disjoint_Ioo, not_le, max_lt_iff, lt_min_iff, lt_min_iff]
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hov
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  constructor
  · rintro ⟨J, hd, hu⟩
    by_cases h₁ : 1 ∈ J
    · have h₀ : 0 ∉ J := fun h ↦ hover (hd h h₁ (by decide))
      have single (i : Fin 2) (hi : i ∈ J) : i = 1 := by fin_cases i <;> simp_all
      have same := (centered_subset hr').mp (covered_by_one single hu 1)
      simp only [sub_self, abs_zero, zero_add] at same
      exact ⟨by nlinarith, (centered_subset hr).mp (covered_by_one single hu 0)⟩
    · have single (i : Fin 2) (hi : i ∈ J) : i = 0 := by fin_cases i <;> simp_all
      have same := (centered_subset hr).mp (covered_by_one single hu 0)
      simp only [sub_self, abs_zero, zero_add] at same
      have hk : 1 ≤ k := by nlinarith
      have other := (centered_subset hr').mp (covered_by_one single hu 1)
      rw [abs_sub_comm (x 1)] at other
      refine ⟨hk, ?_⟩
      calc
        |x 0 - x 1| + r 0 ≤ |x 0 - x 1| + r 1 := by linarith
        _ ≤ k * r 0 := other
        _ ≤ k * r 1 := mul_le_mul_of_nonneg_left hs (zero_le_one.trans hk)
  · rintro ⟨hk, h₀⟩
    refine ⟨{1}, by simp, iUnion_subset fun i ↦ ?_⟩
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
    fin_cases i
    · exact (centered_subset hr).mpr h₀
    · apply (centered_subset hr').mpr
      change |x 1 - x 1| + r 1 ≤ k * r 1
      simpa using (mul_le_mul_of_nonneg_right hk hr'.le)

/-- **No positive factor below three works in the finite Vitali interval lemma.**
Given $0<k<3$, there exists a finite list of open intervals $(x_i-r_i,x_i+r_i)$ with
positive radii such that no pairwise disjoint sublist covers their union when the radius of
each chosen interval is multiplied by $k$ without moving its center.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §4A, Exercise 4,
p. 106, https://measure.axler.net/. -/
theorem exists_finite_intervals_no_vitali_dilation {k : ℝ} (hk : k ∈ Ioo 0 3) :
    ∃ (n : ℕ) (x r : Fin n → ℝ), (∀ i, 0 < r i) ∧
      ¬∃ J : Finset (Fin n), (J : Set (Fin n)).PairwiseDisjoint (fun i ↦ I (x i) (r i)) ∧
        ⋃ i, I (x i) (r i) ⊆ ⋃ j ∈ J, I (x j) (k * r j) := by
  let d := (k + 1) / 2
  have hd₀ : 0 < d := by dsimp [d]; linarith [hk.1]
  have hd₂ : d < 2 := by dsimp [d]; linarith [hk.2]
  let x : Fin 2 → ℝ := ![0, d]
  let r : Fin 2 → ℝ := fun _ ↦ 1
  have hx : |x 0 - x 1| = d := by simp [x, abs_of_pos hd₀]
  refine ⟨2, x, r, fun _ ↦ zero_lt_one, fun h ↦ ?_⟩
  have h' := (two_interval_vitali_dilation_iff x r k zero_lt_one le_rfl
    (by rw [hx]; change d < (1 : ℝ) + 1; linarith)).mp h
  have hle : d + 1 ≤ k := by simpa [hx, r] using h'.2
  dsimp [d] at hle
  linarith [hk.2]

local notation "L" => (![0, 9, 14, 21] : Fin 4 → ℝ)
local notation "U" => (![10, 15, 22, 31] : Fin 4 → ℝ)

/-- **Unique disjoint selection for four overlapping intervals.**
Index $(0,10),(9,15),(14,22),(21,31)$ by $0,1,2,3$, respectively. For a set $J$ of
indices, the selected intervals are pairwise disjoint and their concentric triples cover the
union of all four intervals if and only if $J=\{0,3\}$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §4A, Example 4.5,
p. 103, https://measure.axler.net/. -/
theorem four_interval_vitali_selection_iff (J : Finset (Fin 4)) :
    ((J : Set (Fin 4)).PairwiseDisjoint (fun i ↦ Ioo (L i) (U i)) ∧
      ⋃ i, Ioo (L i) (U i) ⊆ ⋃ j ∈ J, Ioo (2 * L j - U j) (2 * U j - L j)) ↔ J = {0, 3} := by
  let A (i : Fin 4) := Ioo (L i) (U i)
  let B (i : Fin 4) := Ioo (2 * L i - U i) (2 * U i - L i)
  change ((J : Set (Fin 4)).PairwiseDisjoint A ∧ ⋃ i, A i ⊆ ⋃ j ∈ J, B j) ↔ _
  constructor
  · rintro ⟨hd, hu⟩
    have force₀ (i : Fin 4) (hi : (1 : ℝ) ∈ B i) : i = 0 := by
      fin_cases i <;> norm_num [B, mem_Ioo] at *
    have force₃ (i : Fin 4) (hi : (30 : ℝ) ∈ B i) : i = 3 := by
      fin_cases i <;> norm_num [B, mem_Ioo] at *
    have p₀ : (1 : ℝ) ∈ A 0 := by norm_num [A, mem_Ioo]
    have p₃ : (30 : ℝ) ∈ A 3 := by norm_num [A, mem_Ioo]
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (hu (mem_iUnion.mpr ⟨0, p₀⟩))
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (hu (mem_iUnion.mpr ⟨3, p₃⟩))
    have h₀ : 0 ∈ J := force₀ i hi' ▸ hi
    have h₃ : 3 ∈ J := force₃ j hj' ▸ hj
    have h₁ : 1 ∉ J := fun h ↦ Set.disjoint_left.mp (hd h₀ h (by decide))
      (by norm_num [A, mem_Ioo] : (19 / 2 : ℝ) ∈ A 0) (by norm_num [A, mem_Ioo])
    have h₂ : 2 ∉ J := fun h ↦ Set.disjoint_left.mp (hd h h₃ (by decide))
      (by norm_num [A, mem_Ioo] : (43 / 2 : ℝ) ∈ A 2) (by norm_num [A, mem_Ioo])
    ext i
    fin_cases i <;> simp_all
  · rintro rfl
    constructor
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> norm_num [Function.onFun, A] at *
    · rintro t ht
      obtain ⟨i, hi⟩ := mem_iUnion.mp ht
      have bounds : 0 < t ∧ t < 31 := by
        fin_cases i <;> norm_num [A, mem_Ioo] at hi <;> constructor <;> linarith
      by_cases h : t < 20
      · refine mem_iUnion₂.mpr ⟨0, by simp, ?_⟩
        norm_num [B, mem_Ioo]
        exact ⟨by linarith [bounds.1], h⟩
      · refine mem_iUnion₂.mpr ⟨3, by simp, ?_⟩
        norm_num [B, mem_Ioo]
        constructor <;> linarith [bounds.2]

end Real
