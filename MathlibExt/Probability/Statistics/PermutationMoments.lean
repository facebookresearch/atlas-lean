/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moments of centered rows under a common uniform permutation

For fixed rows `x` and `y`, `beta x y π` is the subject average of `x i * y (π i)`.
All permutation expectations below average over *every* permutation, including when entries
of the rows tie. Different rows in a product always use the same permutation.

The covariance statements use `uniformOn Set.univ` on the permutation group with the discrete
σ-algebra. This module sets `MeasurableSpace (Equiv.Perm (Fin n)) := ⊤` locally; users can make
the same local choice when writing covariance expressions. No global instance is installed.

Reference: J. L. Larson and A. B. Owen, *Moment based gene set tests*, BMC Bioinformatics
16:132 (2015), Lemmas 1–2, Corollaries 1–2 and Equation (6).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.PermutationMoments

open Finset
open scoped BigOperators

variable {n : ℕ}

/-- The covariance statistic for centered rows, with the second row permuted. The normalization
is the number of subjects, not the degrees of freedom. -/
noncomputable def beta (x y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  𝔼 i, x i * y (π i)

private theorem removePositions (s : Finset (Fin n)) (j : Fin n)
    (w : Equiv.Perm (Fin n) → ℝ) (f : Fin n → ℝ)
    (hw : ∀ t ∉ s, ∀ π, w (π * Equiv.swap j t) = w π) :
    ((n : ℝ) - s.card) * (𝔼 π, w π * f (π j)) =
      𝔼 π, w π * ((∑ a, f a) - ∑ a ∈ s, f (π a)) := by
  have he (t : Fin n) (ht : t ∉ s) :
      (𝔼 π, w π * f (π t)) = 𝔼 π, w π * f (π j) := by
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap j t))
    intro π
    change w π * f (π t) = w (π * Equiv.swap j t) * f ((π * Equiv.swap j t) j)
    simp [hw t ht, Equiv.Perm.mul_apply]
  have hc : (sᶜ.card : ℝ) = (n : ℝ) - s.card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub]
    simpa using s.card_le_univ
  rw [← hc, ← nsmul_eq_mul, ← Finset.sum_const]
  calc
    _ = ∑ t ∈ sᶜ, 𝔼 π, w π * f (π t) :=
      sum_congr rfl fun t ht => (he t (mem_compl.mp ht)).symm
    _ = _ := by
      rw [← Finset.expect_sum_comm]
      apply Finset.expect_congr rfl
      intro π _
      rw [← mul_sum, ← Equiv.sum_comp π f, ← sum_compl_add_sum s]
      ring

private theorem expect_at (i : Fin n) (f : Fin n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), f (π i)) = 𝔼 a, f a := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt i.isLt
  have h := removePositions ∅ i (fun _ => 1) f (by simp)
  simp only [Finset.card_empty, Nat.cast_zero, sub_zero, one_mul, sum_empty,
    Fintype.expect_const] at h
  rw [Fintype.expect_eq_sum_div_card f, Fintype.card_fin, eq_div_iff hn, mul_comm]
  exact h

/-- A centered permuted row has zero association in expectation, even if the fixed row is not
centered. -/
theorem expect_beta (x y : Fin n → ℝ) (hy : ∑ i, y i = 0) :
    (𝔼 π, beta x y π) = 0 := by
  unfold beta
  rw [Finset.expect_comm]
  simp only [← Finset.mul_expect, expect_at, Fintype.expect_eq_sum_div_card y, hy,
    zero_div, mul_zero, expect_const_zero]

private theorem twoPositions (i j : Fin n) (hij : i ≠ j) (u v : Fin n → ℝ) :
    ((n : ℝ) - 1) * (𝔼 π : Equiv.Perm (Fin n), u (π i) * v (π j)) =
      (𝔼 a, u a) * (∑ a, v a) - 𝔼 a, u a * v a := by
  have h := removePositions {i} j (fun π => u (π i)) v (by
    intro t ht π
    have hit : i ≠ t := fun e => ht (by simp [e])
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hit])
  simpa only [card_singleton, Nat.cast_one, sum_singleton, mul_sub,
    Finset.expect_sub_distrib, ← Finset.expect_mul, expect_at,
    expect_at i (fun a => u a * v a)] using h

/-- Empirical product moment of two subject rows, with divisor `n`. -/
noncomputable def cross (x z : Fin n → ℝ) : ℝ := 𝔼 i, x i * z i

private theorem two (hn : 2 ≤ n) (y : Fin n → ℝ) (hy : ∑ i, y i = 0)
    {i j : Fin n} (hij : i ≠ j) :
    (𝔼 π : Equiv.Perm (Fin n), y (π i) * y (π j)) = -cross y y / (n - 1 : ℝ) := by
  have h := twoPositions i j hij y y
  rw [hy, mul_zero, zero_sub] at h
  have h1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact (eq_div_iff h1).2 ((mul_comm ..).trans h)

private noncomputable def weight (x f : Fin n → ℝ) : ℝ := ∑ i, x i * f i

private theorem weight_add (x f g : Fin n → ℝ) :
    weight x (fun i => f i + g i) = weight x f + weight x g := by
  simp only [weight, mul_add, sum_add_distrib]

private theorem weight_const (x : Fin n → ℝ) (c : ℝ) :
    weight x (fun _ => c) = (∑ i, x i) * c := (Finset.sum_mul ..).symm

private theorem weight_hit (x f : Fin n → ℝ) (j : Fin n) :
    weight x (fun i => if i = j then f i else 0) = x j * f j := by
  simp [weight, mul_ite]

private theorem weight_expect (x : Fin n → ℝ) {α : Type*} [Fintype α] (f : α → Fin n → ℝ) :
    (𝔼 p, weight x (f p)) = weight x (fun i => 𝔼 p, f p i) := by
  simp only [weight, Finset.expect_sum_comm, ← Finset.mul_expect]

private theorem weight_scale (x f : Fin n → ℝ) (c : ℝ) :
    weight x f * c = weight x (fun i => f i * c) := by
  simp only [weight, Finset.sum_mul, mul_assoc]

private theorem beta_eq (x y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    beta x y π = weight x (fun i => y (π i)) / n := by
  simp [beta, Fintype.expect_eq_sum_div_card, weight]

/-- Larson–Owen, Lemma 1. Let `2 ≤ n`, and suppose the fixed row `z` and the permuted row `y`
each sum to zero; the fixed row `x` need not be centered. For a uniform permutation `π`, the
expectation of `beta x y π * beta z y π` is `cross y y * cross x z / (n - 1)`. -/
theorem expect_beta_mul (hn : 2 ≤ n) (x z y : Fin n → ℝ) (hz : ∑ i, z i = 0)
    (hy : ∑ i, y i = 0) :
    (𝔼 π, beta x y π * beta z y π) = cross y y * cross x z / (n - 1 : ℝ) := by
  let m := cross y y
  let b := -m / (n - 1 : ℝ)
  have kernel (i j : Fin n) : (𝔼 π : Equiv.Perm (Fin n), y (π i) * y (π j)) =
      b + (if j = i then m - b else 0) := by
    split_ifs with h
    · subst j
      rw [expect_at i (fun t => y t * y t)]
      change m = _
      ring
    · simpa [b, m] using two hn y hy (Ne.symm h)
  have prodw (π : Equiv.Perm (Fin n)) :
      beta x y π * beta z y π =
        weight x (fun i => weight z (fun j => y (π i) * y (π j))) / (n : ℝ)^2 := by
    simp only [beta_eq, div_mul_div_comm, sq, weight_scale, mul_comm (y (π _)) (weight z _)]
    simp only [mul_comm]
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  simp_rw [prodw]
  rw [← Finset.expect_div, weight_expect]
  simp only [weight_expect, kernel, weight_add, weight_const, hz, zero_mul, zero_add,
    weight_hit, ← weight_scale]
  simp only [weight, cross, Fintype.expect_eq_sum_div_card, Fintype.card_fin, b, m]
  field_simp
  ring

/-- The empirical fourth power of the permuted row. -/
noncomputable def fourthPower (y : Fin n → ℝ) : ℝ := 𝔼 i, y i ^ 4

/-- The five entries of Larson–Owen's matrix `A` applied to `(μ₂², μ₄)`, in order:
four equal, triple, two pairs, one pair, all distinct. The interpretation as five permutation
moments requires `4 ≤ n` and a centered row (see `patternMoments`). -/
noncomputable def patternValues (n : ℕ) (u v : ℝ) : Fin 5 → ℝ :=
  ![v, -v / (n - 1 : ℝ), (n * u - v) / (n - 1 : ℝ),
    (-n * u + 2 * v) / ((n - 1 : ℝ) * (n - 2 : ℝ)),
    (3 * n * u - 6 * v) / ((n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ))]

private theorem triplePair (hn : 4 ≤ n) (y : Fin n → ℝ) (hy : ∑ i, y i = 0)
    {i j : Fin n} (hij : i ≠ j) :
    let a := patternValues n (cross y y ^ 2) (fourthPower y)
    (𝔼 π : Equiv.Perm (Fin n), y (π i)^3 * y (π j)) = a 1 ∧
    (𝔼 π : Equiv.Perm (Fin n), y (π i)^2 * y (π j)^2) = a 2 := by
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hs : ∑ a, y a ^ 2 = (n : ℝ) * cross y y := by
    simp only [cross, ← sq, ← Fintype.card_mul_expect, Fintype.card_fin]
  have h3 := twoPositions i j hij (fun a => y a ^ 3) y
  have h2 := twoPositions i j hij (fun a => y a ^ 2) (fun a => y a ^ 2)
  simp only [hy, mul_zero, zero_sub, ← pow_succ] at h3
  have hs2 : (𝔼 a, y a ^ 2) = cross y y := by simp [cross, sq]
  have hs4 (a : Fin n) : y a ^ 2 * y a ^ 2 = y a ^ 4 := by ring
  simp only [hs, hs4, hs2] at h2
  change _ = -fourthPower y / _ ∧ _ = (_ - fourthPower y) / _
  constructor
  · exact (eq_div_iff h1).2 ((mul_comm ..).trans h3)
  · apply (eq_div_iff h1).2
    rw [mul_comm, h2]
    change cross y y * ((n : ℝ) * cross y y) - fourthPower y = _
    ring

private theorem onePair (hn : 4 ≤ n) (y : Fin n → ℝ) (hy : ∑ i, y i = 0)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (𝔼 π : Equiv.Perm (Fin n), y (π i)^2 * y (π j) * y (π k)) =
      patternValues n (cross y y ^ 2) (fourthPower y) 3 := by
  have h := removePositions {i, j} k (fun π => y (π i)^2 * y (π j)) y (by
    intro t ht π
    have ht' : t ≠ i ∧ t ≠ j := by simpa using ht
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hik ht'.1.symm,
      Equiv.swap_apply_of_ne_of_ne hjk ht'.2.symm])
  have expand (a b : ℝ) : a^2 * b * (0 - (a + b)) = -(a^3 * b) - a^2 * b^2 := by ring
  obtain ⟨h31, h22⟩ := triplePair hn y hy hij
  simp only [hy, card_insert_of_notMem, mem_singleton, hij, not_false_eq_true, card_singleton,
    sum_insert, sum_singleton, expand, Finset.expect_sub_distrib, Finset.expect_neg_distrib,
    h31, h22] at h
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  change ((n : ℝ) - 2) * _ = -(-fourthPower y / _) - (_ - fourthPower y) / _ at h
  change _ = (-((n : ℝ)) * _ + 2 * _) / _
  field_simp at h ⊢
  linarith only [h]

private theorem distinctFour (hn : 4 ≤ n) (y : Fin n → ℝ) (hy : ∑ i, y i = 0)
    {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) :
    (𝔼 π : Equiv.Perm (Fin n), y (π i) * y (π j) * y (π k) * y (π l)) =
      patternValues n (cross y y ^ 2) (fourthPower y) 4 := by
  have h := removePositions {i,j,k} l (fun π => y (π i) * y (π j) * y (π k)) y (by
    intro t ht π
    have ht' : t ≠ i ∧ t ≠ j ∧ t ≠ k := by simpa using ht
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hil ht'.1.symm,
      Equiv.swap_apply_of_ne_of_ne hjl ht'.2.1.symm, Equiv.swap_apply_of_ne_of_ne hkl ht'.2.2.symm])
  have ex (a b c : ℝ) : a*b*c*(0-(a+(b+c))) = -(a^2*b*c) - b^2*a*c - c^2*a*b := by ring
  simp only [hy, card_insert_of_notMem, mem_insert, mem_singleton, hij, hik, hjk,
    or_self, not_false_eq_true, card_singleton, sum_insert, sum_singleton, ex,
    Finset.expect_sub_distrib, Finset.expect_neg_distrib, onePair hn y hy hij hik hjk,
    onePair hn y hy hij.symm hjk hik, onePair hn y hy hik.symm hjk.symm hij] at h
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (n : ℝ) - 3 ≠ 0 := by linarith
  change ((n : ℝ) - 3) * _ = -((_+_) / _) - ((-↑n * _ + _) / _) - ((-↑n * _ + _) / _) at h
  change _ = (3 * (n : ℝ) * _ - 6 * _) / _
  field_simp at h ⊢
  linarith only [h]

/-- For `4 ≤ n`, a row `y` with `∑ i, y i = 0`, and distinct positions `i, j, k, l`, the
fourth moments of `y ∘ π` under a uniform permutation `π` are the five entries of
`patternValues n (cross y y ^ 2) (fourthPower y)`. In order, these are the expectations for
four equal indices, a triple and a singleton, two pairs, one pair and two singletons, and four
distinct indices. -/
theorem patternMoments (hn : 4 ≤ n) (y : Fin n → ℝ) (hy : ∑ i, y i = 0)
    {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) :
    let a := patternValues n (cross y y ^ 2) (fourthPower y)
    (𝔼 π : Equiv.Perm (Fin n), y (π i)^4) = a 0 ∧
    (𝔼 π : Equiv.Perm (Fin n), y (π i)^3 * y (π j)) = a 1 ∧
    (𝔼 π : Equiv.Perm (Fin n), y (π i)^2 * y (π j)^2) = a 2 ∧
    (𝔼 π : Equiv.Perm (Fin n), y (π i)^2 * y (π j) * y (π k)) = a 3 ∧
    (𝔼 π : Equiv.Perm (Fin n), y (π i) * y (π j) * y (π k) * y (π l)) = a 4 :=
  ⟨expect_at i (fun t => y t^4), (triplePair hn y hy hij).1, (triplePair hn y hy hij).2,
    onePair hn y hy hij hik hjk, distinctFour hn y hy hij hik hil hjk hjl hkl⟩

-- The equality partition of four ordered positions; column order is the one in `patternValues`.
private def shape (i j k l : Fin n) : Fin 5 :=
  if j = i then
    if k = i then (if l = i then 0 else 1)
    else if l = i then 1 else if l = k then 2 else 3
  else if k = i then (if l = i then 1 else if l = j then 2 else 3)
  else if k = j then (if l = j then 1 else if l = i then 2 else 3)
  else if l = i ∨ l = j ∨ l = k then 3 else 4

private theorem kernelFour (hn : 4 ≤ n) (y : Fin n → ℝ) (hy : ∑ i, y i = 0)
    (i j k l : Fin n) :
    (𝔼 π : Equiv.Perm (Fin n), y (π i) * y (π j) * y (π k) * y (π l)) =
      patternValues n (cross y y ^ 2) (fourthPower y) (shape i j k l) := by
  let a := patternValues n (cross y y ^ 2) (fourthPower y)
  have h4 (u : Fin n) : (𝔼 π : Equiv.Perm (Fin n), y (π u)^4) = a 0 :=
    expect_at u (fun t => y t^4)
  have h31 (u v : Fin n) (h : u ≠ v) := (triplePair hn y hy h).1
  have h22 (u v : Fin n) (h : u ≠ v) := (triplePair hn y hy h).2
  have h211 (u v w : Fin n) (h : u ≠ v) (h' : u ≠ w) (h'' : v ≠ w) :=
    onePair hn y hy h h' h''
  have permute (f g : Equiv.Perm (Fin n) → ℝ) (c : ℝ) (h : (𝔼 π, g π) = c)
      (eq : ∀ π, f π = g π) : (𝔼 π, f π) = c := (congrArg (expect univ) (funext eq)).trans h
  by_cases ji : j = i
  · subst j
    by_cases ki : k = i
    · subst k
      by_cases li : l = i
      · subst l
        simpa [shape, *] using
          permute _ _ _ (h4 i) (fun π => by ring)
      · simpa [shape, *] using
          permute _ _ _ (h31 i l (Ne.symm li)) (fun π => by ring)
    · by_cases li : l = i
      · subst l
        simpa [shape, *] using
          permute _ _ _ (h31 i k (Ne.symm ki)) (fun π => by ring)
      · by_cases lk : l = k
        · subst l
          simpa [shape, *] using
            permute _ _ _ (h22 i k (Ne.symm ki)) (fun π => by ring)
        · simpa [shape, *] using
            permute _ _ _ (h211 i k l (Ne.symm ki) (Ne.symm li) (Ne.symm lk)) (fun π => by ring)
  · by_cases ki : k = i
    · subst k
      by_cases li : l = i
      · subst l
        simpa [shape, *] using
          permute _ _ _ (h31 i j (Ne.symm ji)) (fun π => by ring)
      · by_cases lj : l = j
        · subst l
          simpa [shape, *] using
            permute _ _ _ (h22 i j (Ne.symm ji)) (fun π => by ring)
        · simpa [shape, *] using
            permute _ _ _ (h211 i j l (Ne.symm ji) (Ne.symm li) (Ne.symm lj)) (fun π => by ring)
    · by_cases kj : k = j
      · subst k
        by_cases li : l = i
        · subst l
          simpa [shape, *, Ne.symm ji] using
            permute _ _ _ (h22 i j (Ne.symm ji)) (fun π => by ring)
        · by_cases lj : l = j
          · subst l
            simpa [shape, *] using
              permute _ _ _ (h31 j i ji) (fun π => by ring)
          · simpa [shape, *] using
              permute _ _ _ (h211 j i l ji (Ne.symm lj) (Ne.symm li)) (fun π => by ring)
      · by_cases li : l = i
        · subst l
          simpa [shape, *] using
            permute _ _ _ (h211 i j k (Ne.symm ji) (Ne.symm ki) (Ne.symm kj)) (fun π => by ring)
        · by_cases lj : l = j
          · subst l
            simpa [shape, *] using
              permute _ _ _ (h211 j i k ji (Ne.symm kj) (Ne.symm ki)) (fun π => by ring)
          · by_cases lk : l = k
            · subst l
              simpa [shape, *] using
                permute _ _ _ (h211 k i j ki kj (Ne.symm ji)) (fun π => by ring)
            · simpa [shape, *] using
                distinctFour hn y hy (Ne.symm ji) (Ne.symm ki) (Ne.symm li) (Ne.symm kj)
                  (Ne.symm lj) (Ne.symm lk)

private def delta (i j : Fin n) : ℝ := if i = j then 1 else 0

-- Expand an arbitrary function of the equality pattern in indicators of equality constraints.
-- The free singleton blocks in the first three terms disappear on contracting with centered rows.
private theorem expandShape (a : Fin 5 → ℝ) (i j k l : Fin n) :
    a (shape i j k l) = a 4 +
    (a 3 - a 4) * (delta j i + delta k i + delta l i + delta k j + delta l j + delta l k) +
    (a 1 - 3*a 3 + 2*a 4) * (delta j i * delta k i + delta j i * delta l i +
      delta k i * delta l i + delta k j * delta l j) +
    (a 2 - 2*a 3 + a 4) * (delta j i * delta l k + delta k i * delta l j +
      delta k j * delta l i) +
    (a 0 - 4*a 1 - 3*a 2 + 12*a 3 - 6*a 4) * (delta j i * delta k i * delta l i) := by
  by_cases hji : j = i <;> by_cases hki : k = i <;> by_cases hkj : k = j <;>
    by_cases hli : l = i <;> by_cases hlj : l = j <;> by_cases hlk : l = k <;>
    simp_all [shape, delta] <;> ring

private theorem weight_left (x f : Fin n → ℝ) (c : ℝ) :
    weight x (fun i => c * f i) = c * weight x f := by
  simp only [weight, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem weight_delta (x : Fin n → ℝ) (j : Fin n) :
    weight x (fun i => delta i j) = x j := by simp [weight, delta, mul_ite]

/-- The empirical product moment of four fixed rows. -/
noncomputable def crossFour (x z u v : Fin n → ℝ) : ℝ := 𝔼 i, x i * z i * u i * v i

/-- The sum of the three pairings of the empirical second moments (`X̄*` in Lemma 2). -/
noncomputable def pairings (x z u v : Fin n → ℝ) : ℝ :=
  cross x z * cross u v + cross x u * cross z v + cross x v * cross z u

private noncomputable def contract (x z u v : Fin n → ℝ)
    (f : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ :=
  weight x fun i => weight z fun j => weight u fun k => weight v fun l => f i j k l

private theorem contract_shape (x z u v : Fin n → ℝ) (hx : ∑ i, x i = 0) (hz : ∑ i, z i = 0)
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) (a : Fin 5 → ℝ) :
    contract x z u v (fun i j k l => a (shape i j k l)) =
      (a 2 - 2*a 3 + a 4) * (n^2 * pairings x z u v) +
      (a 0 - 4*a 1 - 3*a 2 + 12*a 3 - 6*a 4) * (n * crossFour x z u v) := by
  have raw (b c : Fin n → ℝ) : weight b c = n * cross b c := by
    simpa [weight, cross] using (Fintype.card_mul_expect (fun i => b i * c i)).symm
  have diag : cross x (fun i => z i * u i * v i) = crossFour x z u v := by
    simp [cross, crossFour, mul_assoc]
  simp only [contract, expandShape, weight_add, weight_const, weight_left, ← weight_scale,
    weight_delta, hx, hz, hu, hv, zero_mul, zero_add, add_zero]
  simp only [diag, raw, pairings]
  ring

private theorem sum_complement (s : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ i ∈ sᶜ, f i = (∑ i, f i) - ∑ i ∈ s, f i :=
  eq_sub_of_add_eq (Finset.sum_compl_add_sum s f)

private theorem sum_distinct_three (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ i, ∑ j ∈ ({i} : Finset _)ᶜ, ∑ k ∈ ({i,j} : Finset _)ᶜ, f i j k) =
      (∑ i, ∑ j, ∑ k, f i j k) - (∑ i, ∑ k, f i i k) -
      (∑ i, ∑ j, f i j i) - (∑ i, ∑ j, f i j j) + 2 * ∑ i, f i i i := by
  have step (i j : Fin n) (h : j ∈ ({i} : Finset _)ᶜ) :
      (∑ k ∈ ({i,j} : Finset _)ᶜ, f i j k) = (∑ k, f i j k) - (f i j i + f i j j) := by
    have h' : j ≠ i := by simpa using h
    simp [sum_complement, Ne.symm h', sub_eq_add_neg, add_comm, add_left_comm]
  simp_rw [Finset.sum_congr rfl (step _)]
  simp only [sum_complement, sum_singleton, sum_sub_distrib, sum_add_distrib]
  ring

/-- Larson–Owen, Equation (6), for any four-index array with zero sums along each single
coordinate. On distinct ordered indices, only the three pair contractions and the all-equal
diagonal survive. No product representation of the array, or lower bound on `n`, is needed. -/
theorem sum_distinct_four_of_sum_eq_zero (f : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h₁ : ∀ j k l, ∑ i, f i j k l = 0) (h₂ : ∀ i k l, ∑ j, f i j k l = 0)
    (h₃ : ∀ i j l, ∑ k, f i j k l = 0) (h₄ : ∀ i j k, ∑ l, f i j k l = 0) :
    (∑ i, ∑ j ∈ ({i} : Finset _)ᶜ, ∑ k ∈ ({i,j} : Finset _)ᶜ,
      ∑ l ∈ ({i,j,k} : Finset _)ᶜ, f i j k l) =
      (∑ i, ∑ j, (f i i j j + f i j i j + f i j j i)) - 6 * ∑ i, f i i i i := by
  have step (i j : Fin n) (hj : j ∈ ({i} : Finset _)ᶜ) (k : Fin n)
      (hk : k ∈ ({i,j} : Finset _)ᶜ) :
      (∑ l ∈ ({i,j,k} : Finset _)ᶜ, f i j k l) = -(f i j k i + f i j k j + f i j k k) := by
    have hj' : j ≠ i := by simpa using hj
    have hk' : k ≠ i ∧ k ≠ j := by simpa using hk
    simp [sum_complement, h₄, Ne.symm hj', Ne.symm hk'.1, Ne.symm hk'.2, sub_eq_add_neg,
      add_comm, add_left_comm]
  have trim (i : Fin n) :
      (∑ j ∈ ({i} : Finset _)ᶜ, ∑ k ∈ ({i,j} : Finset _)ᶜ,
        ∑ l ∈ ({i,j,k} : Finset _)ᶜ, f i j k l) =
      ∑ j ∈ ({i} : Finset _)ᶜ, ∑ k ∈ ({i,j} : Finset _)ᶜ,
        -(f i j k i + f i j k j + f i j k k) :=
    sum_congr rfl fun j hj => sum_congr rfl (step i j hj)
  have hk (i : Fin n) : (∑ j, ∑ k, f i j k k) = 0 := by rw [sum_comm]; simp [h₂]
  have hj : (∑ i, ∑ j, f i j j j) = 0 := by rw [sum_comm]; simp [h₁]
  simp_rw [trim]
  rw [sum_distinct_three]
  simp only [sum_neg_distrib, sum_add_distrib, h₃, h₂, hk, hj, sum_const_zero, zero_add, add_zero]
  ring

/-- Equation (6), specialized to products of four centered rows: summing over pairwise
 distinct indices leaves the three pairings minus six copies of the full diagonal. -/
theorem sum_distinct_four (x z u v : Fin n → ℝ) (hx : ∑ i, x i = 0) (hz : ∑ i, z i = 0)
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) :
    (∑ i, ∑ j, ∑ k, ∑ l, if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
      then x i * z j * u k * v l else 0) = n^2 * pairings x z u v - 6*n*crossFour x z u v := by
  let a : Fin 5 → ℝ := ![0,0,0,0,1]
  have eqv (i j k l : Fin n) : a (shape i j k l) =
      if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then 1 else 0 := by
    unfold shape
    split_ifs <;> first | rfl | grind
  have h := contract_shape x z u v hx hz hu hv a
  simp only [contract, weight, Finset.mul_sum, eqv, mul_ite, mul_zero, mul_one] at h
  simpa [a, mul_assoc, sub_eq_add_neg] using h

/-- The scalar contraction in Lemma 2. `a` lists the five pattern moments, `p` is `X̄*/n²`,
and `d` is `X̄₄/n³`. The five linear forms multiplying `a` are precisely the rows of matrix `B`. -/
noncomputable def fourthContraction (a : Fin 5 → ℝ) (p d : ℝ) : ℝ :=
  a 0*d + a 1*(-4*d) + a 2*(p-3*d) + a 3*(-2*p+12*d) + a 4*(p-6*d)

private theorem product_four (x z u v y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    beta x y π * beta z y π * beta u y π * beta v y π =
      contract x z u v (fun i j k l => y (π i)*y (π j)*y (π k)*y (π l)) / (n : ℝ)^4 := by
  simp only [beta_eq, div_mul_div_comm, contract, weight_left, ← weight_scale]
  ring

/-- Larson–Owen, Lemma 2. Let `4 ≤ n` and suppose each of the four fixed rows `x, z, u, v`
and the permuted row `y` sums to zero. Under one common uniform permutation `π`, the expectation of
`beta x y π * beta z y π * beta u y π * beta v y π` is `fourthContraction a p d`, where
`a = patternValues n (cross y y ^ 2) (fourthPower y)`, `p = pairings x z u v / n²` and
`d = crossFour x z u v / n³`. The bound makes `n`, `n - 1`, `n - 2` and `n - 3` nonzero. -/
theorem expect_beta_four (hn : 4 ≤ n) (x z u v y : Fin n → ℝ)
    (hx : ∑ i, x i = 0) (hz : ∑ i, z i = 0) (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (hy : ∑ i, y i = 0) :
    (𝔼 π, beta x y π * beta z y π * beta u y π * beta v y π) =
      fourthContraction (patternValues n (cross y y ^ 2) (fourthPower y))
        (pairings x z u v / (n : ℝ)^2) (crossFour x z u v / (n : ℝ)^3) := by
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp_rw [product_four]
  rw [← Finset.expect_div]
  simp only [contract, weight_expect, kernelFour hn y hy]
  rw [← contract, contract_shape x z u v hx hz hu hv]
  unfold fourthContraction
  field_simp
  ring

open MeasureTheory ProbabilityTheory

private theorem integral_uniform {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    (∫ i, f i ∂uniformOn Set.univ) = 𝔼 i, f i := by
  rw [integral_fintype (Integrable.of_finite), Fintype.expect_eq_sum_div_card]
  simp [measureReal_def, uniformOn_univ, div_eq_inv_mul, ← Finset.mul_sum]

private theorem covariance_uniform {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f g : α → ℝ) :
    cov[f, g; uniformOn Set.univ] = (𝔼 i, f i * g i) - (𝔼 i, f i) * (𝔼 i, g i) := by
  have lp (h : α → ℝ) : MemLp h 2 (uniformOn Set.univ) :=
    eLpNorm_lt_top_of_finite .of_discrete
  rw [covariance_eq_sub (lp f) (lp g), integral_uniform, integral_uniform, integral_uniform]
  rfl

-- The finite permutation group is equipped with its discrete σ-algebra.
local instance : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- Larson–Owen, Corollary 1. For `2 ≤ n`, if `z` and `y` sum to zero, the covariance of
`beta x y` and `beta z y` under the uniform law on permutations is
`cross y y * cross x z / (n - 1)`. The fixed row `x` need not be centered. -/
theorem covariance_beta (hn : 2 ≤ n) (x z y : Fin n → ℝ) (hz : ∑ i, z i = 0)
    (hy : ∑ i, y i = 0) : cov[beta x y, beta z y; uniformOn Set.univ] =
      cross y y * cross x z / (n - 1 : ℝ) := by
  rw [covariance_uniform, expect_beta_mul hn x z y hz hy, expect_beta x y hy, zero_mul, sub_zero]

/-- Suppose the fixed rows `x, z` and the permuted row `y` each sum to zero and have strictly
positive second moments `cross x x`, `cross z z`, and `cross y y`, respectively. These hypotheses
force `2 ≤ n`. Under a common uniform permutation, `beta x y` and `beta z y` both have positive
variance and their Pearson correlation is `cross x z / (√(cross x x) * √(cross z z))`, the signed
sample correlation of the fixed rows. No correlation is asserted in a zero-variance case. -/
theorem correlation_beta (x z y : Fin n → ℝ) (hx : ∑ i, x i = 0)
    (hz : ∑ i, z i = 0) (hy : ∑ i, y i = 0)
    (px : 0 < cross x x) (pz : 0 < cross z z) (py : 0 < cross y y) :
    let P := uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))
    0 < cov[beta x y, beta x y; P] ∧ 0 < cov[beta z y, beta z y; P] ∧
    cov[beta x y, beta z y; P] / (√cov[beta x y, beta x y; P] * √cov[beta z y, beta z y; P]) =
      cross x z / (√(cross x x) * √(cross z z)) := by
  have hn : 2 ≤ n := by
    by_contra! h
    have hsmall : n = 0 ∨ n = 1 := by omega
    have hzero : ∀ i, x i = 0 := by
      rcases hsmall with rfl | rfl
      · exact fun i => Fin.elim0 i
      · have hi (i : Fin 1) : i = 0 := by
          apply Fin.ext
          change i.val = 0
          have := i.isLt
          omega
        have huniv : (univ : Finset (Fin 1)) = {0} := by
          ext i
          simp [hi i]
        have hx0 : x 0 = 0 := by simpa only [huniv, sum_singleton] using hx
        exact fun i => (congrArg x (hi i)).trans hx0
    simpa [cross, hzero] using px
  dsimp only
  rw [covariance_beta hn x x y hx hy, covariance_beta hn z z y hz hy,
    covariance_beta hn x z y hz hy]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) - 1 := by linarith
  let c := cross y y / (n - 1 : ℝ)
  have hc : 0 < c := div_pos py hp
  have scale (t : ℝ) : cross y y * t / (n - 1 : ℝ) = c * t := by dsimp [c]; ring
  simp only [scale, Real.sqrt_mul hc.le]
  refine ⟨mul_pos hc px, mul_pos hc pz, ?_⟩
  rw [show √c * √(cross x x) * (√c * √(cross z z)) = c * (√(cross x x) * √(cross z z)) by
    calc _ = (√c * √c) * (√(cross x x) * √(cross z z)) := by ring
         _ = _ := by rw [Real.mul_self_sqrt hc.le]]
  exact mul_div_mul_left _ _ hc.ne'

/-- Larson–Owen, Corollary 2. Let `4 ≤ n` and suppose the fixed rows `x, z` and the permuted
row `y` each sum to zero. Under one uniform permutation, the covariance of the squared statistics
`(beta x y)²` and `(beta z y)²` is `fourthContraction a p d - μ₂² * cross x x * cross z z / (n-1)²`,
where `μ₂ = cross y y`, `a = patternValues n (μ₂ ^ 2) (fourthPower y)`,
`p = (cross x x * cross z z + 2 * (cross x z)²) / n²` and `d = crossFour x x z z / n³`. -/
theorem covariance_beta_sq (hn : 4 ≤ n) (x z y : Fin n → ℝ) (hx : ∑ i, x i = 0)
    (hz : ∑ i, z i = 0) (hy : ∑ i, y i = 0) :
    cov[fun π => (beta x y π)^2, fun π => (beta z y π)^2; uniformOn Set.univ] =
      fourthContraction (patternValues n (cross y y ^ 2) (fourthPower y))
        ((cross x x * cross z z + 2 * cross x z ^ 2) / (n : ℝ)^2)
        (crossFour x x z z / (n : ℝ)^3) -
          cross y y ^ 2 * cross x x * cross z z / (n - 1 : ℝ)^2 := by
  have h2 : 2 ≤ n := by omega
  have ep (b : Fin n → ℝ) (hb : ∑ i, b i = 0) := expect_beta_mul h2 b b y hb hy
  have h := expect_beta_four hn x x z z y hx hx hz hz hy
  rw [covariance_uniform]
  simp only [sq, ← mul_assoc, ep x hx, ep z hz, h, pairings]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring_nf

end MathlibExt.Probability.Statistics.PermutationMoments
