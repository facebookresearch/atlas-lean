/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import MathlibExt.Combinatorics.Additive.AtLeastDistinctSumset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Group.Int.Sum
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.SumsetsMinimumDistinctTerms
import MathlibExt.Combinatorics.Additive.SumsetsMinimumDistinctTermsDiasDaSilvaHamidoune

/-!
# Sharp lower bound for sums with at least `r` distinct terms modulo a prime

For a prime `p`, a nonempty `A ⊆ ℤ/pℤ` with `|A| = k` and natural numbers `r, h` with
`1 ≤ r ≤ k` and `r ≤ h`, the set `h^{(≥ r)} A` of sums of `h` elements of `A` with at least `r`
distinct terms has at least `min(p, h (k - 1) - r (r - 1) + 1)` elements, and the bound is
attained by `A = {0, 1, …, k - 1}` whenever `k ≤ p` and `h (k - 1) - r (r - 1) + 1 ≤ p`.

The lower bound combines the decomposition `h^{(≥ r)} A = (h - r) A + r^∧ A` with the
Cauchy–Davenport theorem, its iterated form `|n A| ≥ min(p, n (k - 1) + 1)`, and the
Dias da Silva–Hamidoune theorem `|r^∧ A| ≥ min(p, r k - r² + 1)`. For the sharpness, each sum of
`h^{(≥ r)} {0, 1, …, k - 1}` is the residue of an integer `Y + Z`, where
`0 ≤ Y ≤ (h - r) (k - 1)` and `Z` is a sum of `r` distinct integers in `[0, k - 1]`, so that
`r (r - 1) / 2 ≤ Z ≤ r (k - 1) - r (r - 1) / 2` by Mathlib's sharp bounds for sums of bounded
finite sets of integers.

## Main statements

* `MetaMathlibExt.atLeastDistinctSumset_card_ge_zmod`

## References

* Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
  Article A12, Theorem 9, equation (6) (`integers-2025-A12-thm-9`).
-/

namespace MetaMathlibExt

open Finset
open scoped Pointwise

/-- The iterated sumset `n A` of a nonempty `A ⊆ ℤ/pℤ` has at least `min(p, n (|A| - 1) + 1)`
elements, including `n = 0`, where `0 A = {0}`. -/
private theorem min_le_card_nsmul_zmod {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p))
    (hA : A.Nonempty) (n : ℕ) : min p (n * (A.card - 1) + 1) ≤ (n • A).card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_mul, zero_add]
    exact (min_le_right _ _).trans hA.nsmul.card_pos
  · simpa only [Nat.mul_sub_one] using cauchy_davenport_nsmul hp A hA n hn

/-- The restricted sumset `r^∧ A` is nonempty when `r ≤ |A|`. -/
private theorem restrictedSumset_nonempty {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) (r : ℕ) (hrk : r ≤ A.card) : (restrictedSumset r A).Nonempty :=
  (powersetCard_nonempty.mpr hrk).image _

/-- The bound splits over the decomposition `h^{(≥ r)} A = (h - r) A + r^∧ A`:
`h (k - 1) - r (r - 1) = (h - r) (k - 1) + r (k - r)`. -/
private theorem bound_eq_add (k r h : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) (hrh : r ≤ h) :
    h * (k - 1) - r * (r - 1) + 1 = (h - r) * (k - 1) + r * (k - r) + 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, k = s + 1 + u := ⟨k - (s + 1), by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, h = s + 1 + a := ⟨h - (s + 1), by omega⟩
  have e : (s + 1 + a) * (s + u) = (s + 1) * s + (a * (s + u) + (s + 1) * u) := by ring
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, show s + 1 + u - 1 = s + u by omega, e]

/-- Every element of `n {0, 1, …, k - 1}` in `ℤ/pℤ` is the residue of some `Y ≤ n (k - 1)`. -/
private theorem exists_le_of_mem_nsmul_image_range {p k : ℕ} (n : ℕ) (y : ZMod p)
    (hy : y ∈ n • (range k).image (fun i : ℕ => (i : ZMod p))) :
    ∃ Y : ℕ, Y ≤ n * (k - 1) ∧ y = Y := by
  induction n generalizing y with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero] at hy
    exact ⟨0, Nat.zero_le _, by rw [hy, Nat.cast_zero]⟩
  | succ n ih =>
    rw [succ_nsmul, Finset.mem_add] at hy
    obtain ⟨y₁, hy₁, a, ha, rfl⟩ := hy
    obtain ⟨Y₁, hY₁, rfl⟩ := ih y₁ hy₁
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    have hi' := mem_range.mp hi
    refine ⟨Y₁ + i, ?_, by push_cast; rfl⟩
    rw [Nat.succ_mul]
    omega

/-- A set of `r` natural numbers below `k` has sum `Z` with `L ≤ Z` and `Z + L ≤ r (k - 1)`,
where `L = 0 + 1 + ⋯ + (r - 1)`, by Mathlib's sharp bounds for sums of finite sets of integers. -/
private theorem sum_bounds_of_subset_range (B : Finset ℕ) (k : ℕ) (hB : B ⊆ range k) :
    ∑ i ∈ range B.card, i ≤ ∑ i ∈ B, i ∧
      ∑ i ∈ B, i + ∑ i ∈ range B.card, i ≤ B.card * (k - 1) := by
  set S : Finset ℤ := B.map Nat.castEmbedding with hS
  have hmem (x : ℤ) (hx : x ∈ S) : 0 ≤ x ∧ x ≤ (k : ℤ) - 1 := by
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    have := mem_range.mp (hB hi)
    simp only [Nat.castEmbedding_apply]
    omega
  have hlow := Finset.sum_range_le_sum (s := S) (c := 0) fun x hx => (hmem x hx).1
  have hup := Finset.sum_le_sum_range (s := S) (c := (k : ℤ) - 1) fun x hx => (hmem x hx).2
  have hcard : S.card = B.card := card_map _
  have hsum : ∑ x ∈ S, x = ((∑ i ∈ B, i : ℕ) : ℤ) := by
    rw [hS, sum_map, Nat.cast_sum]
    rfl
  rw [hcard, hsum] at hlow hup
  simp only [zero_add] at hlow
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hup
  push_cast at hlow hup
  have hk : (k : ℤ) - 1 ≤ ((k - 1 : ℕ) : ℤ) := by omega
  have hmul : (B.card : ℤ) * ((k : ℤ) - 1) ≤ (B.card : ℤ) * ((k - 1 : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left hk (Int.natCast_nonneg _)
  constructor
  · have : ((∑ i ∈ range B.card, i : ℕ) : ℤ) ≤ ((∑ i ∈ B, i : ℕ) : ℤ) := by
      push_cast
      exact hlow
    exact_mod_cast this
  · have : ((∑ i ∈ B, i + ∑ i ∈ range B.card, i : ℕ) : ℤ) ≤ ((B.card * (k - 1) : ℕ) : ℤ) := by
      push_cast
      omega
    exact_mod_cast this

/-- Every element of `r^∧ {0, 1, …, k - 1}` in `ℤ/pℤ`, for `k ≤ p`, is the residue of some `Z`
with `L ≤ Z` and `Z + L ≤ r (k - 1)`, where `L = 0 + 1 + ⋯ + (r - 1)`. -/
private theorem exists_le_of_mem_restrictedSumset_image_range {p k : ℕ} (hkp : k ≤ p) (r : ℕ)
    (z : ZMod p) (hz : z ∈ restrictedSumset r ((range k).image (fun i : ℕ => (i : ZMod p)))) :
    ∃ Z : ℕ, ∑ i ∈ range r, i ≤ Z ∧ Z + ∑ i ∈ range r, i ≤ r * (k - 1) ∧ z = Z := by
  have hinj : Set.InjOn (fun i : ℕ => (i : ZMod p)) (range k) :=
    (CharP.natCast_injOn_Iio (ZMod p) p).mono fun i hi => (mem_range.mp hi).trans_le hkp
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hz
  obtain ⟨hBA, hBr⟩ := mem_powersetCard.mp hB
  set B' := (range k).filter fun i : ℕ => (i : ZMod p) ∈ B with hB'
  have hB'inj : Set.InjOn (fun i : ℕ => (i : ZMod p)) B' := hinj.mono (filter_subset _ _)
  have himage : B'.image (fun i : ℕ => (i : ZMod p)) = B := by
    ext a
    simp only [hB', mem_image, mem_filter]
    constructor
    · rintro ⟨i, ⟨-, hi⟩, rfl⟩
      exact hi
    · intro ha
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hBA ha)
      exact ⟨i, ⟨hi, ha⟩, rfl⟩
  have hcard : B'.card = r := by rw [← card_image_of_injOn hB'inj, himage, hBr]
  obtain ⟨hlow, hup⟩ := sum_bounds_of_subset_range B' k (filter_subset _ _)
  rw [hcard] at hlow hup
  exact ⟨∑ i ∈ B', i, hlow, hup, by rw [← himage, sum_image hB'inj, Nat.cast_sum]⟩

/-- For `k ≤ p`, `1 ≤ r ≤ k` and `r ≤ h`, the set `h^{(≥ r)} {0, 1, …, k - 1}` in `ℤ/pℤ` has at
most `h (k - 1) - r (r - 1) + 1` elements: its sums are the residues of the integers in
`[L, h (k - 1) - L]`, where `L = 0 + 1 + ⋯ + (r - 1)`. -/
private theorem card_atLeastDistinctSumset_image_range_le {p k : ℕ} (hkp : k ≤ p) (r h : ℕ)
    (hr : 1 ≤ r) (hrk : r ≤ k) (hrh : r ≤ h) :
    (atLeastDistinctSumset h r ((range k).image fun i : ℕ => (i : ZMod p))).card ≤
      h * (k - 1) - r * (r - 1) + 1 := by
  set A : Finset (ZMod p) := (range k).image fun i : ℕ => (i : ZMod p) with hAdef
  have hA : A.Nonempty := (nonempty_range_iff.mpr (by omega)).image _
  have hAcard : A.card = k := by
    rw [hAdef, card_image_of_injOn ((CharP.natCast_injOn_Iio (ZMod p) p).mono
      fun i hi => (mem_range.mp hi).trans_le hkp), card_range]
  -- `h^{(≥ r)} A` lies in the residues of `[L, h (k - 1) - L]`, `L = 0 + 1 + ⋯ + (r - 1)`.
  set L := ∑ i ∈ range r, i with hL
  have hL2 : L * 2 = r * (r - 1) := sum_range_id_mul_two r
  have hsplit : (h - r) * (k - 1) + r * (k - 1) = h * (k - 1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hrh]
  have hsub : atLeastDistinctSumset h r A ⊆
      (Icc L (h * (k - 1) - L)).image fun i : ℕ => (i : ZMod p) := by
    rw [atLeastDistinctSumset_eq_nsmul_add_restrictedSumset A hA r h hr (by omega) hrh]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨Y, hY, rfl⟩ := exists_le_of_mem_nsmul_image_range (h - r) y hy
    obtain ⟨Z, hZ₁, hZ₂, rfl⟩ := exists_le_of_mem_restrictedSumset_image_range hkp r z hz
    exact mem_image.mpr ⟨Y + Z, mem_Icc.mpr ⟨by omega, by omega⟩, by push_cast; rfl⟩
  have hrr : r * (r - 1) ≤ h * (k - 1) := Nat.mul_le_mul hrh (by omega)
  calc (atLeastDistinctSumset h r A).card
      ≤ ((Icc L (h * (k - 1) - L)).image fun i : ℕ => (i : ZMod p)).card := card_le_card hsub
    _ ≤ (Icc L (h * (k - 1) - L)).card := card_image_le
    _ = h * (k - 1) - r * (r - 1) + 1 := by rw [Nat.card_Icc]; omega

/-- **Sharp lower bound for sums with at least $r$ distinct terms modulo a prime.** Let $p$ be a
prime, and for natural numbers $h, r$ and a finite set $A \subseteq \mathbb{Z}/p\mathbb{Z}$ write
$h^{(\ge r)}A$ for the set of sums of $h$ elements of $A$, repetitions allowed, in which at least
$r$ distinct elements occur. If $A$ is nonempty with $|A| = k$, $1 \le r \le k$ and $r \le h$,
then $|h^{(\ge r)}A| \ge \min\{p,\ h(k - 1) - r(r - 1) + 1\}$. The bound is sharp: for all
natural numbers $k, r, h$ with $1 \le r \le k \le p$, $r \le h$ and
$h(k - 1) - r(r - 1) + 1 \le p$ there is a set $A \subseteq \mathbb{Z}/p\mathbb{Z}$ with
$|A| = k$ and $|h^{(\ge r)}A| = h(k - 1) - r(r - 1) + 1$.

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 9, equation (6) (`integers-2025-A12-thm-9`). -/
public theorem atLeastDistinctSumset_card_ge_zmod {p : ℕ} (hp : p.Prime) :
    (∀ (A : Finset (ZMod p)), A.Nonempty → ∀ r h : ℕ, 1 ≤ r → r ≤ A.card → r ≤ h →
      min p (h * (A.card - 1) - r * (r - 1) + 1) ≤ (atLeastDistinctSumset h r A).card) ∧
    ∀ k r h : ℕ, 1 ≤ r → r ≤ k → k ≤ p → r ≤ h → h * (k - 1) - r * (r - 1) + 1 ≤ p →
      ∃ A : Finset (ZMod p), A.card = k ∧
        (atLeastDistinctSumset h r A).card = h * (k - 1) - r * (r - 1) + 1 := by
  have lower (A : Finset (ZMod p)) (hA : A.Nonempty) (r h : ℕ) (hr : 1 ≤ r) (hrk : r ≤ A.card)
      (hrh : r ≤ h) :
      min p (h * (A.card - 1) - r * (r - 1) + 1) ≤ (atLeastDistinctSumset h r A).card := by
    rw [atLeastDistinctSumset_eq_nsmul_add_restrictedSumset A hA r h hr hrk hrh,
      bound_eq_add A.card r h hr hrk hrh]
    have hX := min_le_card_nsmul_zmod hp A hA (h - r)
    have hY := dias_da_silva_hamidoune hp A hA r hr hrk
    rw [show r * A.card - r ^ 2 = r * (A.card - r) by rw [Nat.mul_sub, sq]] at hY
    have hYne := restrictedSumset_nonempty A r hrk
    have hXpos := hA.nsmul (n := h - r) |>.card_pos
    have hYpos := hYne.card_pos
    refine le_trans (le_min (min_le_left _ _) ?_) (ZMod.cauchy_davenport hp hA.nsmul hYne)
    rcases min_le_iff.mp hX with hX | hX <;> rcases min_le_iff.mp hY with hY | hY
    · exact (min_le_left _ _).trans (by omega)
    · exact (min_le_left _ _).trans (by omega)
    · exact (min_le_left _ _).trans (by omega)
    · exact (min_le_right _ _).trans (by omega)
  refine ⟨lower, fun k r h hr hrk hkp hrh hle => ?_⟩
  set A : Finset (ZMod p) := (range k).image fun i : ℕ => (i : ZMod p) with hAdef
  have hinj : Set.InjOn (fun i : ℕ => (i : ZMod p)) (range k) :=
    (CharP.natCast_injOn_Iio (ZMod p) p).mono fun i hi => (mem_range.mp hi).trans_le hkp
  have hAcard : A.card = k := by rw [hAdef, card_image_of_injOn hinj, card_range]
  have hA : A.Nonempty := card_pos.mp (by omega)
  refine ⟨A, hAcard, le_antisymm ?_ ?_⟩
  · exact card_atLeastDistinctSumset_image_range_le hkp r h hr hrk hrh
  · have := lower A hA r h hr (by omega) hrh
    rwa [hAcard, min_eq_right hle] at this

end MetaMathlibExt
