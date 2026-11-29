/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp

/-!
# Expected number of prefix minima in a random permutation

In a uniformly random ordering of distinct values, the entry in position `i + 1` is
strictly smaller than all earlier entries with probability `1 / (i + 1)`. The expected
number of such records is the harmonic number of the list length. The first entry counts
as a record, and the empty list has zero records. Swapping two positions in a fixed prefix
gives the symmetry of the unique minimum in that prefix.

Source: D. M. Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 7,
“Computing the Minimum,” pp. 50–51.
-/

@[expose] public section

open scoped BigOperators ENNReal
open Finset
open Cslib.Algorithms.Lean.TimeM (uniformPermutation)

namespace Cslib.Algorithms.Lean.Geometry

variable {α : Type*} [LinearOrder α]

/-- The indicator of a strict prefix minimum in a list. The index `i` starts at zero;
the first entry is a record, and an out-of-range index has indicator zero. -/
def prefixMinimumIndicator (xs : List α) (i : ℕ) : ℕ :=
  if h : i < xs.length then
    if ∀ j : Fin xs.length, j.val < i → xs.get ⟨i, h⟩ < xs.get j then 1 else 0
  else 0

/-- Count the entries strictly smaller than all preceding entries, including the first
entry of a nonempty list. The count is zero for the empty list. -/
def prefixMinimumCount (xs : List α) : ℕ :=
  ∑ i : Fin xs.length, prefixMinimumIndicator xs i.val

private def leastIndicator {n : ℕ} (f : Fin n → α) (i p : Fin n) : ℝ :=
  if ∀ j ∈ Iic i, f p ≤ f j then 1 else 0

private theorem sum_leastIndicator {n : ℕ} (f : Fin n → α) (hf : Function.Injective f)
    (i : Fin n) : ∑ p ∈ Iic i, leastIndicator f i p = 1 := by
  classical
  obtain ⟨p, hp, hmin⟩ := exists_min_image (Iic i) f ⟨i, mem_Iic.mpr le_rfl⟩
  rw [sum_eq_single p]
  · exact ite_eq_left hmin
  · intro q hq hqp
    have hn : ¬ ∀ j ∈ Iic i, f q ≤ f j := by
      intro h
      exact hqp (hf (le_antisymm (h p hp) (hmin q hq)))
    exact ite_eq_right hn
  · exact fun h => (h hp).elim

private theorem swap_mem_Iic {n : ℕ} {i p q : Fin n} (hp : p ∈ Iic i) (hq : q ∈ Iic i)
    {j : Fin n} (hj : j ∈ Iic i) : Equiv.swap p q j ∈ Iic i := by
  by_cases h₁ : j = p
  · subst j
    simpa only [Equiv.swap_apply_left] using hq
  by_cases h₂ : j = q
  · subst j
    simpa only [Equiv.swap_apply_right] using hp
  simpa only [Equiv.swap_apply_of_ne_of_ne h₁ h₂] using hj

private theorem leastIndicator_swap {n : ℕ} (f : Fin n → α) {i p q : Fin n}
    (hp : p ∈ Iic i) (hq : q ∈ Iic i) :
    leastIndicator (f ∘ Equiv.swap p q) i q = leastIndicator f i p := by
  have hs (j : Fin n) : Equiv.swap p q (Equiv.swap p q j) = j := by simp
  simp only [leastIndicator, Function.comp_apply, Equiv.swap_apply_right]
  congr 1
  apply propext
  constructor
  · intro h j hj
    simpa only [hs] using h (Equiv.swap p q j) (swap_mem_Iic hp hq hj)
  · intro h j hj
    exact h _ (swap_mem_Iic hp hq hj)

private theorem average_leastIndicator {n : ℕ} (f : Fin n → α) (hf : Function.Injective f)
    (i : Fin n) :
    (n.factorial : ℝ)⁻¹ * (∑ σ : Equiv.Perm (Fin n), leastIndicator (f ∘ σ) i i) =
      ((i.val + 1 : ℕ) : ℝ)⁻¹ := by
  classical
  let a (p : Fin n) := ∑ σ : Equiv.Perm (Fin n), leastIndicator (f ∘ σ) i p
  have ha (p : Fin n) (hp : p ∈ Iic i) : a p = a i := by
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap p i))
    intro σ
    change leastIndicator (f ∘ σ) i p = leastIndicator ((f ∘ σ) ∘ Equiv.swap p i) i i
    exact (leastIndicator_swap (f ∘ σ) hp (mem_Iic.mpr le_rfl)).symm
  have htotal : (∑ p ∈ Iic i, a p) = (n.factorial : ℝ) := by
    simp only [a]
    rw [sum_comm]
    simp_rw [sum_leastIndicator _ (hf.comp (Equiv.injective _))]
    simp [Fintype.card_perm]
  have hcard : ((i.val + 1 : ℕ) : ℝ) * a i = (n.factorial : ℝ) := by
    rw [sum_congr rfl ha, sum_const, nsmul_eq_mul, Fin.card_Iic] at htotal
    exact htotal
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hi : ((i.val + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i.val
  change (n.factorial : ℝ)⁻¹ * a i = _
  field_simp
  simpa only [mul_comm] using hcard

private theorem cast_indicator_ofFn {n : ℕ} (f : Fin n → α) (hf : Function.Injective f)
    (i : Fin n) :
    (prefixMinimumIndicator (List.ofFn f) i.val : ℝ) = leastIndicator f i i := by
  have hi : i.val < (List.ofFn f).length := by simp
  have ofFn_lt {j : ℕ} (hj : j < (List.ofFn f).length) : j < n := by
    rwa [List.length_ofFn] at hj
  have hof {j : Fin (List.ofFn f).length} :
      (List.ofFn f).get j = f ⟨j.val, ofFn_lt j.isLt⟩ := by simp
  have he : (∀ j : Fin (List.ofFn f).length, j.val < i.val →
      (List.ofFn f).get ⟨i.val, hi⟩ < (List.ofFn f).get j) ↔
      ∀ j ∈ Iic i, f i ≤ f j := by
    simp only [hof, mem_Iic]
    constructor
    · intro h j hj
      rcases lt_or_eq_of_le hj with hji | rfl
      · exact (h ⟨j.val, by simp⟩ hji).le
      · exact le_rfl
    · intro h j hji
      let k : Fin n := ⟨j.val, ofFn_lt j.isLt⟩
      exact lt_of_le_of_ne (h k (le_of_lt hji)) (fun heq =>
        (ne_of_lt hji) (congrArg Fin.val (hf heq).symm))
  unfold prefixMinimumIndicator leastIndicator
  rw [dite_eq_left hi]
  simp only [he, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

omit [LinearOrder α] in
private theorem uniformPermutation_mean_eq (xs : List α) (cost : List α → ℕ) :
    ((uniformPermutation xs).expectENN (fun ys => (cost ys : ℝ≥0∞))).toReal =
      (xs.length.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin xs.length), (cost (List.ofFn (xs.get ∘ σ)) : ℝ) :=
  TimeM.expectedTime_uniformPermutation_toReal (fun ys => ⟨(), cost ys⟩) xs

/-- **Record probability under a uniform rearrangement.** For a list of distinct values
in a linear order, the entry at zero-based index `i` is strictly smaller than all earlier
entries with probability `1 / (i + 1)`. This probability is the expected value of the
zero-one prefix-minimum indicator, read in `ℝ`. The first position has probability one.

Source: D. M. Mount, *Computational Geometry*, Spring 2020, Lecture 7, pp. 50–51. -/
theorem prefixMinimum_probability_uniformPermutation (xs : List α) (hx : xs.Nodup)
    (i : Fin xs.length) :
    ((uniformPermutation xs).expectENN
      (fun ys => (prefixMinimumIndicator ys i.val : ℝ≥0∞))).toReal =
      ((i.val + 1 : ℕ) : ℝ)⁻¹ := by
  rw [uniformPermutation_mean_eq]
  simp_rw [cast_indicator_ofFn _ (hx.injective_get.comp (Equiv.injective _))]
  exact average_leastIndicator xs.get hx.injective_get i

/-- **Expected number of prefix minima of a random permutation.** In a uniform rearrangement
of a list of distinct values in a linear order, the expected number of strict prefix minima,
read in `ℝ` via `toReal`, is the harmonic number of the list length. The first entry counts;
for the empty list this real value is zero.

Source: D. M. Mount, *Computational Geometry*, Spring 2020, Lecture 7, pp. 50–51. -/
theorem expected_prefixMinimumCount_uniformPermutation (xs : List α) (hx : xs.Nodup) :
    ((uniformPermutation xs).expectENN
      (fun ys => (prefixMinimumCount ys : ℝ≥0∞))).toReal = (harmonic xs.length : ℝ) := by
  classical
  rw [uniformPermutation_mean_eq]
  have hcount (σ : Equiv.Perm (Fin xs.length)) :
      (prefixMinimumCount (List.ofFn (xs.get ∘ σ)) : ℝ) =
        ∑ i : Fin xs.length, (prefixMinimumIndicator (List.ofFn (xs.get ∘ σ)) i.val : ℝ) := by
    rw [prefixMinimumCount, Nat.cast_sum]
    apply Fintype.sum_equiv (Fin.castOrderIso List.length_ofFn).toEquiv
    intro i
    rfl
  simp_rw [hcount]
  rw [sum_comm, mul_sum]
  simp_rw [cast_indicator_ofFn _ (hx.injective_get.comp (Equiv.injective _)),
    average_leastIndicator xs.get hx.injective_get]
  calc
    (∑ i : Fin xs.length, ((i.val + 1 : ℕ) : ℝ)⁻¹) =
        ∑ i ∈ range xs.length, ((i + 1 : ℕ) : ℝ)⁻¹ :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i + 1 : ℕ) : ℝ)⁻¹) xs.length
    _ = (harmonic xs.length : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

end Cslib.Algorithms.Lean.Geometry
