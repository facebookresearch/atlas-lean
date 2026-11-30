/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Reciprocal sums of sets with distinct subset sums (Erdős Problem 350)

For a finite set of natural numbers with distinct subset sums, the sum of the reciprocals of its
members is strictly less than two. Distinctness rules out zero by comparing `∅` with `{0}`. The
empty set has sum zero; for a nonempty set the statement is Theorem 1 below.

The proof here compares the sums of the smallest `k` members with the sums of the first `k`
powers of two, then uses finite summation by parts instead of the integration in the published
proof.

## References

* S. J. Benkoski and P. Erdős, *On Weird and Pseudoperfect Numbers*, Mathematics of
  Computation 28 (1974), no. 126, pp. 617–623, Theorem 1 (p. 617) and the sharper bound
  and equality remark following its proof (p. 619), https://doi.org/10.1090/S0025-5718-1974-0347726-9.
  The authors credit C. Ryavec for the published proof of Theorem 1.
* A prior formalization of the discrete argument is `Erdos350.lean` in `plby/lean-proofs`,
  https://github.com/plby/lean-proofs/blob/main/src/v4.24.0/ErdosProblems/Erdos350.lean.
  See `sum_ge_two_pow_sub_one` for the prefix count and `sum_inv_le_sum_inv_of_sum_ge`
  for the comparison by summation by parts.
* T. F. Bloom, *Erdős Problems*, Problem 350, https://www.erdosproblems.com/350.
-/

namespace MathlibExt.NumberTheory.DistinctSubsetSumsReciprocalErdosProblem350Wanted

@[expose] public section

/-- All subsets of `A` have distinct sums. -/
def HasDistinctSubsetSums (A : Finset ℕ) : Prop :=
  ∀ X ⊆ A, ∀ Y ⊆ A, X ≠ Y → ∑ n ∈ X, n ≠ ∑ n ∈ Y, n

/-- Erdős Problem 350: if all subset sums of a finite set `A ⊆ ℕ` are distinct, then
`∑_{n ∈ A} 1/n < 2`. -/
def reciprocalSumLtTwoOfDistinctSubsetSums : Prop :=
  ∀ A : Finset ℕ, HasDistinctSubsetSums A → ∑ n ∈ A, (1 : ℝ) / n < 2

end

open Finset

/- The subset sums are distinct integers in the interval from zero to the full sum. -/
private lemma two_pow_card_le_sum_add_one {A B : Finset ℕ} (hA : HasDistinctSubsetSums A)
    (hBA : B ⊆ A) : 2 ^ B.card ≤ (∑ n ∈ B, n) + 1 := by
  let f (X : Finset ℕ) := ∑ n ∈ X, n
  have hf : Set.InjOn f (↑B.powerset : Set (Finset ℕ)) := by
    intro X hX Y hY heq
    by_contra hne
    exact hA X ((mem_powerset.mp hX).trans hBA) Y ((mem_powerset.mp hY).trans hBA) hne heq
  have hsub : B.powerset.image f ⊆ range ((∑ n ∈ B, n) + 1) := by
    intro m hm
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hm
    exact mem_range.mpr (Nat.lt_succ_of_le (sum_le_sum_of_subset (mem_powerset.mp hX)))
  simpa only [card_image_of_injOn hf, card_powerset, card_range] using card_le_card hsub

/--
Resolved true: Ryavec proved (the proof is reproduced by Benkoski and Erdős) that such `A` has `∑_{n
∈ A} 1/n ≤ 2 - 2^{1 - |A|} < 2`, with equality in the first inequality for nonempty `A` only for
`A = {1, 2, …, 2^k}`; erdosproblems.com/350
lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem #350,
https://www.erdosproblems.com/350 (status PROVED (LEAN)); resolution: S. J. Benkoski and P. Erdős,
On weird and pseudoperfect numbers, Math. Comp. (1974), 617-623, reproducing Ryavec's unpublished
proof; formal proof plby/lean-proofs, src/v4.24.0/ErdosProblems/Erdos350.lean, Ryavec: ∑_{n ∈ A} 1/n
≤ 2 - 2^{1-|A|} (erdosproblems.com/350),
https://github.com/plby/lean-proofs/blob/main/src/v4.24.0/ErdosProblems/Erdos350.lean.
-/
public theorem reciprocalSumLtTwoOfDistinctSubsetSums_holds :
    reciprocalSumLtTwoOfDistinctSubsetSums := by
  intro A hA
  rcases A.eq_empty_or_nonempty with rfl | _
  · norm_num
  have hzero : 0 ∉ A := by
    intro h0
    exact hA ∅ (empty_subset A) {0} (singleton_subset_iff.mpr h0) (by simp) (by simp)
  let e := A.orderEmbOfFin (rfl : A.card = A.card)
  let a (i : ℕ) := if hi : i < A.card then e ⟨i, hi⟩ else 1
  have ha_mem (i : ℕ) (hi : i < A.card) : a i ∈ A := by
    simpa only [a, dite_eq_left hi] using A.orderEmbOfFin_mem rfl ⟨i, hi⟩
  have ha_pos (i : ℕ) : 0 < (a i : ℝ) := by
    by_cases hi : i < A.card
    · exact_mod_cast Nat.pos_of_ne_zero (fun h => hzero (by simpa only [h] using ha_mem i hi))
    · simp [a, hi]
  have ha_strict : StrictMonoOn a (Set.Iio A.card) := by
    intro i hi j hj hij
    simpa only [a, dite_eq_left (Set.mem_Iio.mp hi), dite_eq_left (Set.mem_Iio.mp hj)] using
      e.strictMono (show (⟨i, Set.mem_Iio.mp hi⟩ : Fin A.card) < ⟨j, Set.mem_Iio.mp hj⟩ from hij)
  have ha_subset (k : ℕ) (hk : k ≤ A.card) : (range k).image a ⊆ A := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact ha_mem i ((mem_range.mp hi).trans_le hk)
  have ha_inj (k : ℕ) (hk : k ≤ A.card) : Set.InjOn a (↑(range k) : Set ℕ) :=
    ha_strict.injOn.mono fun _ hj => (mem_range.mp hj).trans_le hk
  let b (i : ℕ) := (2 : ℝ) ^ i
  -- Apply the counting bound to each initial segment of the increasing enumeration.
  have hprefix (k : ℕ) (hk : k ≤ A.card) : ∑ i ∈ range k, b i ≤ ∑ i ∈ range k, (a i : ℝ) := by
    have hcount := two_pow_card_le_sum_add_one hA (ha_subset k hk)
    rw [card_image_of_injOn (ha_inj k hk), card_range, sum_image (ha_inj k hk)] at hcount
    have hgeom : (∑ i ∈ range k, (2 : ℕ) ^ i) + 1 = 2 ^ k := by
      simpa only [Nat.reduceAdd, mul_one] using geom_sum_mul_add (1 : ℕ) k
    have hnat : ∑ i ∈ range k, (2 : ℕ) ^ i ≤ ∑ i ∈ range k, a i := by omega
    change ∑ i ∈ range k, (2 : ℝ) ^ i ≤ ∑ i ∈ range k, (a i : ℝ)
    exact_mod_cast hnat
  let w (i : ℕ) := ((a i : ℝ) * b i)⁻¹
  let d (i : ℕ) := (a i : ℝ) - b i
  have hb_pos (i : ℕ) : 0 < b i := by dsimp [b]; positivity
  have hw_pos (i : ℕ) : 0 < w i := inv_pos.mpr (mul_pos (ha_pos i) (hb_pos i))
  have hw_next (i : ℕ) (hi : i + 1 < A.card) : w (i + 1) ≤ w i := by
    apply inv_anti₀ (mul_pos (ha_pos i) (hb_pos i))
    exact mul_le_mul
      (by exact_mod_cast (ha_strict (show i < A.card by omega) hi (Nat.lt_succ_self i)).le)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ i))
      (hb_pos i).le (ha_pos (i + 1)).le
  have hd (k : ℕ) (hk : k ≤ A.card) : 0 ≤ ∑ i ∈ range k, d i := by
    simpa only [d, sum_sub_distrib] using sub_nonneg.mpr (hprefix k hk)
  -- The reciprocal difference factors exactly; both factors in the denominator increase.
  have hrecip (i : ℕ) : (b i)⁻¹ - (a i : ℝ)⁻¹ = w i * d i := by
    dsimp [w, d]
    field_simp [(ha_pos i).ne', (hb_pos i).ne']
  have hweighted : 0 ≤ ∑ i ∈ range A.card, w i * d i := by
    have hparts := sum_range_by_parts w d A.card
    simp only [smul_eq_mul] at hparts
    rw [hparts]
    refine sub_nonneg.mpr (le_trans (sum_nonpos fun i hi => ?_) ?_)
    · have hi' := mem_range.mp hi
      have his : i + 1 < A.card := by omega
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hw_next i his)) (hd _ his.le)
    · exact mul_nonneg (hw_pos _).le (hd _ le_rfl)
  have hle : (∑ i ∈ range A.card, (a i : ℝ)⁻¹) ≤ ∑ i ∈ range A.card, (b i)⁻¹ := by
    apply sub_nonneg.mp
    rwa [← sum_sub_distrib, sum_congr rfl (fun i _ => hrecip i)]
  have hgeom : (∑ i ∈ range A.card, (b i)⁻¹) < 2 := by
    simp only [b, ← inv_pow]
    rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
    apply (div_lt_iff_of_neg (by norm_num : (2 : ℝ)⁻¹ - 1 < 0)).mpr
    have hp : 0 < ((2 : ℝ)⁻¹) ^ A.card := by positivity
    rw [show (2 : ℝ) * ((2 : ℝ)⁻¹ - 1) = -1 by norm_num]
    simpa only [zero_sub] using sub_lt_sub_right hp (1 : ℝ)
  have ha_image : (range A.card).image a = A := by
    apply eq_of_subset_of_card_le (ha_subset _ le_rfl)
    rw [card_image_of_injOn (ha_inj _ le_rfl), card_range]
  calc
    (∑ n ∈ A, (1 : ℝ) / n) = ∑ n ∈ (range A.card).image a, (1 : ℝ) / n := by rw [ha_image]
    _ = ∑ i ∈ range A.card, (a i : ℝ)⁻¹ := by
      rw [sum_image (ha_inj _ le_rfl)]
      simp only [one_div]
    _ < 2 := hle.trans_lt hgeom

end MathlibExt.NumberTheory.DistinctSubsetSumsReciprocalErdosProblem350Wanted
