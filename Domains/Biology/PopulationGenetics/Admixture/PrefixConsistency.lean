/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Admixture.DiploidLikelihood
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Rectangular discrepancy and finite-prefix padding

A finite prefix can be matched exactly by factors that agree with the truth
outside finitely many rows and columns. The asymptotic average discrepancy of
this padding is zero. Therefore the weighted finite-prefix distance to the
corrected asymptotic near-equivalence set is zero for every fit, not just MLEs.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Theorem 1 (analysis of its target).
-/

@[expose] public section

open Set Finset Filter
open scoped BigOperators Topology

namespace Domains.Biology.PopulationGenetics.AdmixtureMLE

/-- The same first `n` individuals and `m` markers as in a nested sequence
of rectangular experiments.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Theorem 1. -/
def restrictRectangle {K : Type*} (q : Factors ℕ ℕ K) (n m : ℕ) : Factors (Fin n) (Fin m) K :=
  ⟨fun i k => q.Q i k, fun k j => q.P k j⟩

/-- The observable discrepancy is averaged over the actual fitted rectangle.
The asymptotic interpretation uses positive `n` and `m`.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, discrepancy in Theorem 1. -/
noncomputable def rectangleError {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (q v : Factors I J K) : ℝ :=
  (∑ i, ∑ j, |success q i j - success v i j|) / (Fintype.card I * Fintype.card J : ℝ)

/-- The weighted distance using row and column ℓ¹ norms and one-based weights.
Identical finite prefixes have distance zero regardless of later factors.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, metric in Theorem 1. -/
noncomputable def prefixDistance {K : Type*} [Fintype K] {n m : ℕ}
    (q v : Factors (Fin n) (Fin m) K) : ℝ :=
  (∑ i, (∑ k, |q.Q i k - v.Q i k|) / (2 : ℝ) ^ (i.val + 1)) +
    ∑ j, (∑ k, |q.P k j - v.P k j|) / (2 : ℝ) ^ (j.val + 1)

/-- Convergence as both rectangular dimensions go to infinity independently.
No bound couples their relative growth rates.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Theorem 1. -/
def RectLimit (f : ℕ → ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ η > 0, ∃ n₀ m₀ : ℕ, ∀ n ≥ n₀, ∀ m ≥ m₀, |f n m - c| < η

/-- Corrected near-equivalence set, using the printed discrepancy but the
intended strict inequality. The existence of an actual limit is explicit.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Theorem 1 (inequality corrected). -/
def NearEquivalence {K : Type*} [Fintype K] (truth q : Factors ℕ ℕ K) (γ : ℝ) : Prop :=
  Valid q ∧ ∃ c < γ, RectLimit
    (fun n m => rectangleError (restrictRectangle q n m) (restrictRectangle truth n m)) c

/-- Pad finite fitted factors using the true rows and columns past their prefix.
The construction preserves the simplex and frequency constraints independently.

Derived here to test the strength of the weighted-distance consistency claim.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Theorem 1. -/
def pad {K : Type*} {r s : ℕ} (q : Factors (Fin r) (Fin s) K)
    (truth : Factors ℕ ℕ K) : Factors ℕ ℕ K :=
  ⟨fun i k => if h : i < r then q.Q ⟨i,h⟩ k else truth.Q i k,
    fun k j => if h : j < s then q.P k ⟨j,h⟩ else truth.P k j⟩

/-- Padding is valid and reproduces all factors on the fitted prefix.

Derived here by splitting at the affected row and column cutoffs.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Theorem 1. -/
theorem pad_valid_prefix {K : Type*} [Fintype K] {r s : ℕ}
    {q : Factors (Fin r) (Fin s) K} {truth : Factors ℕ ℕ K}
    (hq : Valid q) (ht : Valid truth) :
    Valid (pad q truth) ∧ restrictRectangle (pad q truth) r s = q := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i k
    by_cases hi : i < r
    · simpa only [pad, dite_eq_left hi] using hq.1 ⟨i, hi⟩ k
    · simpa only [pad, dite_eq_right hi] using ht.1 i k
  · intro i
    by_cases hi : i < r
    · simpa only [pad, dite_eq_left hi] using hq.2.1 ⟨i, hi⟩
    · simpa only [pad, dite_eq_right hi] using ht.2.1 i
  · intro k j
    by_cases hj : j < s
    · simpa only [pad, dite_eq_left hj] using hq.2.2 k ⟨j, hj⟩
    · simpa only [pad, dite_eq_right hj] using ht.2.2 k j
  · cases q with
    | mk Q P =>
      unfold restrictRectangle
      congr 1
      · funext i k
        simp [pad, i.isLt]
      · funext k j
        simp [pad, j.isLt]

/-- Only the first `r` rows and the first `s` columns of the success matrix
can differ under padding. In a positive rectangle the averaged difference
is at most `r/n+s/m`.

Derived here by counting the two strips, allowing overlap in the bound.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, discrepancy in Theorem 1. -/
theorem pad_rectangle_le {K : Type*} [Fintype K] {r s : ℕ}
    {q : Factors (Fin r) (Fin s) K} {truth : Factors ℕ ℕ K}
    (hq : Valid q) (ht : Valid truth) (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    rectangleError (restrictRectangle (pad q truth) n m) (restrictRectangle truth n m) ≤
      (r : ℝ) / n + (s : ℝ) / m := by
  have restrictValid (v : Factors ℕ ℕ K) (hv : Valid v) : Valid (restrictRectangle v n m) :=
    ⟨fun i k => hv.1 i k, fun i => hv.2.1 i, fun k j => hv.2.2 k j⟩
  have hV := restrictValid _ (pad_valid_prefix hq ht).1
  have hW := restrictValid _ ht
  let R : Fin n → ℝ := fun i => if i.val < r then 1 else 0
  let S : Fin m → ℝ := fun j => if j.val < s then 1 else 0
  have hcell (i : Fin n) (j : Fin m) :
      |success (restrictRectangle (pad q truth) n m) i j -
        success (restrictRectangle truth n m) i j| ≤ R i + S j := by
    have hu := success_mem_Icc hV i j
    have hv := success_mem_Icc hW i j
    have h : |success (restrictRectangle (pad q truth) n m) i j -
        success (restrictRectangle truth n m) i j| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    by_cases hi : i.val < r <;> by_cases hj : j.val < s
    · simp [R, S, hi, hj]; linarith
    · simpa [R, S, hi, hj] using h
    · simpa [R, S, hi, hj] using h
    · unfold success
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp [R, S, hi, hj, restrictRectangle, pad]
  have count (a b : ℕ) : (∑ i : Fin a, (if i.val < b then (1 : ℝ) else 0)) ≤ (b : ℝ) := by
    rw [← Finset.sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have hc : (univ.filter (fun i : Fin a => i.val < b)).card ≤ (Finset.range b).card :=
      Finset.card_le_card_of_injOn (fun i : Fin a => i.val)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
    simp only [Finset.card_range] at hc
    exact_mod_cast hc
  have hR : (∑ i, R i) ≤ (r : ℝ) := count n r
  have hS : (∑ j, S j) ≤ (s : ℝ) := count m s
  have hsum := sum_le_sum (s := (univ : Finset (Fin n)))
    (fun i _ => sum_le_sum (s := (univ : Finset (Fin m))) (fun j _ => hcell i j))
  unfold rectangleError
  simp only [Fintype.card_fin]
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) * m)).2
  refine hsum.trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  have hsumR := mul_le_mul_of_nonneg_left hR (show (0 : ℝ) ≤ m by positivity)
  have hsumS := mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ n by positivity)
  have hre : ((r : ℝ) / n + (s : ℝ) / m) * ((n : ℝ) * m) = m * r + n * s := by
    field_simp
  rw [hre]
  linarith

/-- The corrected asymptotic near-equivalence set already contains an
extension of every valid fitted prefix, of weighted prefix distance zero.
No maximum-likelihood property is used in this statement.

Derived here by letting both strip fractions tend to zero. This exposes why
that distance event in Theorem 1 does not control fitted probabilities.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Theorem 1. -/
theorem prefix_near_zero {K : Type*} [Fintype K] {r s : ℕ}
    {q : Factors (Fin r) (Fin s) K} {truth : Factors ℕ ℕ K}
    (hq : Valid q) (ht : Valid truth) {γ : ℝ} (hγ : 0 < γ) :
    ∃ v, NearEquivalence truth v γ ∧ prefixDistance q (restrictRectangle v r s) = 0 := by
  obtain ⟨hV, hEq⟩ := pad_valid_prefix hq ht
  refine ⟨pad q truth, ⟨hV, 0, hγ, ?_⟩, ?_⟩
  · intro η hη
    obtain ⟨b, hb⟩ := exists_nat_gt (max (2 * r / η) (max (2 * s / η) 0))
    refine ⟨b, b, ?_⟩
    intro n hn m hm
    have hb' : (0 : ℝ) < b := lt_of_le_of_lt (le_max_right _ _ |>.trans (le_max_right _ _)) hb
    have hn' : (0 : ℝ) < n := hb'.trans_le (by exact_mod_cast hn)
    have hm' : (0 : ℝ) < m := hb'.trans_le (by exact_mod_cast hm)
    have hrn : ((r : ℝ) / n) < η / 2 := by
      apply (div_lt_iff₀ hn').2
      have h := (div_lt_iff₀ hη).mp ((lt_of_le_of_lt (le_max_left _ _) hb).trans_le
        (show (b : ℝ) ≤ n by exact_mod_cast hn))
      nlinarith
    have hsm : ((s : ℝ) / m) < η / 2 := by
      apply (div_lt_iff₀ hm').2
      have h := (div_lt_iff₀ hη).mp ((lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _))
        hb).trans_le (show (b : ℝ) ≤ m by exact_mod_cast hm))
      nlinarith
    rw [sub_zero, abs_of_nonneg (by
      unfold rectangleError
      exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by positivity))]
    exact (pad_rectangle_le hq ht n m (by exact_mod_cast hn') (by exact_mod_cast hm')).trans_lt
      (by linarith)
  · rw [hEq]
    simp [prefixDistance]

end Domains.Biology.PopulationGenetics.AdmixtureMLE
