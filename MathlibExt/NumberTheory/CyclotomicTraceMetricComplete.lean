/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CyclotomicTraceMetric
public import MathlibExt.NumberTheory.SymmetricPowerSums
public import MathlibExt.NumberTheory.CyclotomicTraceMetricCyclotomicDistMomentTwo
public import MathlibExt.NumberTheory.CyclotomicTraceMetricEventuallyAdjoinAddNsmulEq
public import MathlibExt.NumberTheory.CyclotomicTraceMetricAdjoinLeAdjoinOfCyclotomicTraceDistLt
public import MathlibExt.NumberTheory.CyclotomicTraceMetricCyclotomicBoxDiam
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A trace metric on the `p`-th cyclotomic field

Statements from Katerina Saettone, Alexandru Zaharescu and Zhuo Zhang, *On a Special
Metric in Cyclotomic Fields*, INTEGERS 25 (2025), Article A10 (arXiv:2410.22687).

For `K = ℚ(ω)` with `ω` a primitive `p`-th root of unity, `α ∈ K` is sent to the vector
`(Tr_{K/ℚ}(α ω^j))_{1 ≤ j ≤ p-1} ∈ ℚ^{p-1}`; `‖α‖` is its Euclidean length and
`d(α, β) = ‖α - β‖`. The field is any `K` with `IsCyclotomicExtension {p} ℚ K` (for
example `CyclotomicField p ℚ`), and `ω = IsCyclotomicExtension.zeta p ℚ K`.
The box `B(p, N)` consists of the points `a₁ ω + ⋯ + a_{p-1} ω^{p-1}` with integer
`aᵢ ∈ [-N, N]`; it is indexed by its coefficient vectors, which is faithful since
`ω, …, ω^{p-1}` is a `ℚ`-basis of `K`.

The paper fixes `p` an odd prime throughout; statements that also hold for `p = 2`
assume only that `p` is prime.
-/

namespace MetaMathlibExt

@[expose] public section

open IsCyclotomicExtension

variable {p : ℕ} [NeZero p] {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]

section Helpers

private lemma card_Icc_symm (N : ℕ) : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
  rw [Int.card_Icc]
  have h : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]

private lemma card_cyclotomicBox_eq (p N : ℕ) :
    (cyclotomicBox p N).card = (2 * N + 1) ^ (p - 1) := by
  unfold cyclotomicBox
  rw [Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_Icc_symm]

-- Odd powers of `(x - y)` sum to `0` over `[-N, N] × [-N, N]` by swapping `x` and `y`.
private lemma sum_pair_sub_odd (N r : ℕ) (hr : Odd r) :
    ∑ x ∈ Finset.Icc (-(N : ℤ)) N, ∑ y ∈ Finset.Icc (-(N : ℤ)) N,
      ((x - y : ℤ) : ℚ) ^ r = 0 := by
  set S := Finset.Icc (-(N : ℤ)) N
  have hswap :
      ∑ x ∈ S, ∑ y ∈ S, ((x - y : ℤ) : ℚ) ^ r =
        -(∑ x ∈ S, ∑ y ∈ S, ((x - y : ℤ) : ℚ) ^ r) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hneg : ((b - a : ℤ) : ℚ) = -((a - b : ℤ) : ℚ) := by push_cast; ring
    rw [hneg, hr.neg_pow]
  linarith

private lemma sum_pair_sub_sq (N : ℕ) :
    ∑ x ∈ Finset.Icc (-(N : ℤ)) N, ∑ y ∈ Finset.Icc (-(N : ℤ)) N,
      ((x - y : ℤ) : ℚ) ^ 2 =
      (2 * (N : ℚ) + 1) ^ 2 * (2 / 3 * N * (N + 1)) := by
  set S := Finset.Icc (-(N : ℤ)) N
  have h1 : ∑ x ∈ S, (x : ℚ) = 0 := by
    have h := (symmetric_power_sums N).1 1 odd_one
    have hq : ((∑ x ∈ S, x ^ 1 : ℤ) : ℚ) = 0 := by exact_mod_cast h
    simpa [Int.cast_sum] using hq
  have h2 := (symmetric_power_sums N).2.1
  have hC : (S.card : ℚ) = 2 * (N : ℚ) + 1 := by exact_mod_cast card_Icc_symm N
  have hexp : ∀ x y : ℤ, ((x - y : ℤ) : ℚ) ^ 2 =
      (x : ℚ) ^ 2 - 2 * ((x : ℚ) * (y : ℚ)) + (y : ℚ) ^ 2 := fun x y => by push_cast; ring
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hxy : ∑ x ∈ S, ∑ y ∈ S, 2 * ((x : ℚ) * (y : ℚ)) = 0 := by
    simp only [← Finset.mul_sum, h1, mul_zero, Finset.sum_const_zero]
  have hx2 : ∑ x ∈ S, (S.card : ℚ) * (x : ℚ) ^ 2 = (S.card : ℚ) * ∑ x ∈ S, (x : ℚ) ^ 2 := by
    rw [← Finset.mul_sum]
  rw [hxy, hx2, h2, hC]
  ring

private lemma sum_pair_sub_four (N : ℕ) :
    ∑ x ∈ Finset.Icc (-(N : ℤ)) N, ∑ y ∈ Finset.Icc (-(N : ℤ)) N,
      ((x - y : ℤ) : ℚ) ^ 4 =
      (2 * (N : ℚ) + 1) ^ 2 * (2 / 15 * N * (N + 1) * (8 * N ^ 2 + 8 * N - 1)) := by
  set S := Finset.Icc (-(N : ℤ)) N
  have h1 : ∑ x ∈ S, (x : ℚ) = 0 := by
    have h := (symmetric_power_sums N).1 1 odd_one
    have hq : ((∑ x ∈ S, x ^ 1 : ℤ) : ℚ) = 0 := by exact_mod_cast h
    simpa [Int.cast_sum] using hq
  have h3 : ∑ x ∈ S, (x : ℚ) ^ 3 = 0 := by
    have h := (symmetric_power_sums N).1 3 ⟨1, rfl⟩
    have hq : ((∑ x ∈ S, x ^ 3 : ℤ) : ℚ) = 0 := by exact_mod_cast h
    simpa [Int.cast_sum] using hq
  have h2 := (symmetric_power_sums N).2.1
  have h4 := (symmetric_power_sums N).2.2
  have hC : (S.card : ℚ) = 2 * (N : ℚ) + 1 := by exact_mod_cast card_Icc_symm N
  have hexp : ∀ x y : ℤ, ((x - y : ℤ) : ℚ) ^ 4 =
      (x : ℚ) ^ 4 - 4 * ((x : ℚ) ^ 3 * (y : ℚ)) + 6 * ((x : ℚ) ^ 2 * (y : ℚ) ^ 2) -
        4 * ((x : ℚ) * (y : ℚ) ^ 3) + (y : ℚ) ^ 4 := fun x y => by push_cast; ring
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have h31 : ∑ x ∈ S, ∑ y ∈ S, 4 * ((x : ℚ) ^ 3 * (y : ℚ)) = 0 := by
    simp only [← Finset.mul_sum, h1, mul_zero, Finset.sum_const_zero]
  have h13 : ∑ x ∈ S, ∑ y ∈ S, 4 * ((x : ℚ) * (y : ℚ) ^ 3) = 0 := by
    simp only [← Finset.mul_sum, h3, mul_zero, Finset.sum_const_zero]
  have h22 : ∑ x ∈ S, ∑ y ∈ S, 6 * ((x : ℚ) ^ 2 * (y : ℚ) ^ 2) =
      6 * ((∑ x ∈ S, (x : ℚ) ^ 2) * ∑ y ∈ S, (y : ℚ) ^ 2) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hx4 : ∑ x ∈ S, (S.card : ℚ) * (x : ℚ) ^ 4 = (S.card : ℚ) * ∑ x ∈ S, (x : ℚ) ^ 4 := by
    rw [← Finset.mul_sum]
  rw [h31, h13, h22, hx4, h2, h4, hC]
  ring

-- Double box sum of a coordinatewise product factorizes over coordinates.
private lemma sum_sum_box_prod (p N : ℕ) (g : Fin (p - 1) → ℤ → ℤ → ℚ) :
    ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N, ∏ k, g k (a k) (b k) =
      ∏ k, ∑ x ∈ Finset.Icc (-(N : ℤ)) N, ∑ y ∈ Finset.Icc (-(N : ℤ)) N, g k x y := by
  have hinner : ∀ a : Fin (p - 1) → ℤ,
      ∑ b ∈ cyclotomicBox p N, ∏ k, g k (a k) (b k) =
        ∏ k, ∑ y ∈ Finset.Icc (-(N : ℤ)) N, g k (a k) y := fun a => by
    unfold cyclotomicBox
    rw [Finset.sum_prod_piFinset]
  simp_rw [hinner]
  unfold cyclotomicBox
  let h : Fin (p - 1) → ℤ → ℚ := fun k x => ∑ y ∈ Finset.Icc (-(N : ℤ)) N, g k x y
  change ∑ a ∈ Fintype.piFinset (fun _ : Fin (p - 1) => Finset.Icc (-(N : ℤ)) N), ∏ k, h k (a k) =
    ∏ k, ∑ x ∈ Finset.Icc (-(N : ℤ)) N, h k x
  rw [Finset.sum_prod_piFinset]

private lemma sum_pair_const_one (N : ℕ) :
    ∑ _x ∈ Finset.Icc (-(N : ℤ)) N, ∑ _y ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℚ) =
      (2 * (N : ℚ) + 1) ^ 2 := by
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_Icc_symm]
  push_cast
  ring

-- Box sum of `(a i - b i)^4` for a single coordinate `i`.
private lemma sum_box_pow_four (p N : ℕ) (i : Fin (p - 1)) :
    ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N, ((a i - b i : ℤ) : ℚ) ^ 4 =
      (2 * (N : ℚ) + 1) ^ (2 * (p - 1)) *
        (2 / 15 * N * (N + 1) * (8 * N ^ 2 + 8 * N - 1)) := by
  let g : Fin (p - 1) → ℤ → ℤ → ℚ := fun k x y => if k = i then ((x - y : ℤ) : ℚ) ^ 4 else 1
  have hprod : ∀ a b : Fin (p - 1) → ℤ, ∏ k, g k (a k) (b k) = ((a i - b i : ℤ) : ℚ) ^ 4 := by
    intro a b
    rw [Finset.prod_eq_single i (fun k _ hk => by simp [g, hk])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp [g]
  simp_rw [← hprod, sum_sum_box_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hi : ∑ x ∈ Finset.Icc (-(N : ℤ)) N, ∑ y ∈ Finset.Icc (-(N : ℤ)) N, g i x y =
      (2 * (N : ℚ) + 1) ^ 2 * (2 / 15 * N * (N + 1) * (8 * N ^ 2 + 8 * N - 1)) := by
    simpa [g] using sum_pair_sub_four N
  have hrest :
      ∏ k ∈ Finset.univ.erase i,
        ∑ x ∈ Finset.Icc (-(N : ℤ)) N, ∑ y ∈ Finset.Icc (-(N : ℤ)) N, g k x y =
        ((2 * (N : ℚ) + 1) ^ 2) ^ (p - 1 - 1) := by
    have hcongr :
        ∏ k ∈ Finset.univ.erase i,
          ∑ x ∈ Finset.Icc (-(N : ℤ)) N, ∑ y ∈ Finset.Icc (-(N : ℤ)) N, g k x y =
          ∏ _k ∈ Finset.univ.erase i, (2 * (N : ℚ) + 1) ^ 2 := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simpa [g, hki] using sum_pair_const_one N
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hp1 : 1 ≤ p - 1 := Nat.pos_of_ne_zero fun h => by
    have := i.isLt
    omega
  rw [hi, hrest, mul_comm ((2 * (N : ℚ) + 1) ^ 2), mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hp1, ← pow_mul, mul_comm]

-- Box sum of `(a i - b i)^2 * (a j - b j)^2` for distinct coordinates `i ≠ j`.
private lemma sum_box_sq_mul_sq_of_ne (p N : ℕ) {i j : Fin (p - 1)} (hij : i ≠ j) :
    ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
      ((a i - b i : ℤ) : ℚ) ^ 2 * ((a j - b j : ℤ) : ℚ) ^ 2 =
      (2 * (N : ℚ) + 1) ^ (2 * (p - 1)) * (2 / 3 * N * (N + 1)) ^ 2 := by
  let g : Fin (p - 1) → ℤ → ℤ → ℚ := fun k x y =>
    if k = i then ((x - y : ℤ) : ℚ) ^ 2
    else if k = j then ((x - y : ℤ) : ℚ) ^ 2 else 1
  have hprod : ∀ a b : Fin (p - 1) → ℤ,
      ∏ k, g k (a k) (b k) = ((a i - b i : ℤ) : ℚ) ^ 2 * ((a j - b j : ℤ) : ℚ) ^ 2 := by
    intro a b
    have h := Fintype.prod_eq_mul (f := fun k => g k (a k) (b k)) i j hij (fun k hk => by
      simp [g, hk.1, hk.2])
    simpa [g, hij.symm] using h
  simp_rw [← hprod, sum_sum_box_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ hjmem]
  have hi : ∑ x ∈ Finset.Icc (-(N : ℤ)) N, ∑ y ∈ Finset.Icc (-(N : ℤ)) N, g i x y =
      (2 * (N : ℚ) + 1) ^ 2 * (2 / 3 * N * (N + 1)) := by
    simpa [g] using sum_pair_sub_sq N
  have hj : ∑ x ∈ Finset.Icc (-(N : ℤ)) N, ∑ y ∈ Finset.Icc (-(N : ℤ)) N, g j x y =
      (2 * (N : ℚ) + 1) ^ 2 * (2 / 3 * N * (N + 1)) := by
    simpa [g, hij.symm] using sum_pair_sub_sq N
  have hrest :
      ∏ k ∈ (Finset.univ.erase i).erase j,
        ∑ x ∈ Finset.Icc (-(N : ℤ)) N, ∑ y ∈ Finset.Icc (-(N : ℤ)) N, g k x y =
        ((2 * (N : ℚ) + 1) ^ 2) ^ (p - 1 - 2) := by
    have hcongr :
        ∏ k ∈ (Finset.univ.erase i).erase j,
          ∑ x ∈ Finset.Icc (-(N : ℤ)) N, ∑ y ∈ Finset.Icc (-(N : ℤ)) N, g k x y =
          ∏ _k ∈ (Finset.univ.erase i).erase j, (2 * (N : ℚ) + 1) ^ 2 := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      simpa [g, hki, hkj] using sum_pair_const_one N
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem hjmem,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rfl
  have hp2 : 2 ≤ p - 1 := by
    have hcard : 2 ≤ Fintype.card (Fin (p - 1)) :=
      Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
    simpa using hcard
  have hexp : 2 + (p - 1 - 2) = p - 1 := by omega
  rw [hi, hj, hrest]
  have hpow :
      (2 * (N : ℚ) + 1) ^ 2 * ((2 * (N : ℚ) + 1) ^ 2 * ((2 * (N : ℚ) + 1) ^ 2) ^ (p - 1 - 2)) =
        (2 * (N : ℚ) + 1) ^ (2 * (p - 1)) := by
    calc
      (2 * (N : ℚ) + 1) ^ 2 * ((2 * (N : ℚ) + 1) ^ 2 * ((2 * (N : ℚ) + 1) ^ 2) ^ (p - 1 - 2)) =
          ((2 * (N : ℚ) + 1) ^ 2) ^ (2 + (p - 1 - 2)) := by rw [pow_add, pow_two]; ring
      _ = ((2 * (N : ℚ) + 1) ^ 2) ^ (p - 1) := by rw [hexp]
      _ = (2 * (N : ℚ) + 1) ^ (2 * (p - 1)) := by rw [← pow_mul]
  calc
    (2 * (N : ℚ) + 1) ^ 2 * (2 / 3 * N * (N + 1)) *
        ((2 * (N : ℚ) + 1) ^ 2 * (2 / 3 * N * (N + 1)) *
          ((2 * (N : ℚ) + 1) ^ 2) ^ (p - 1 - 2)) =
        ((2 * (N : ℚ) + 1) ^ 2 * ((2 * (N : ℚ) + 1) ^ 2 *
          ((2 * (N : ℚ) + 1) ^ 2) ^ (p - 1 - 2))) * (2 / 3 * N * (N + 1)) ^ 2 := by ring
    _ = (2 * (N : ℚ) + 1) ^ (2 * (p - 1)) * (2 / 3 * N * (N + 1)) ^ 2 := by rw [hpow]

-- Any product of four coordinate differences with an index of odd multiplicity sums to `0`.
private lemma sum_box_four_prod_zero_of_odd (p N : ℕ) (i j k l : Fin (p - 1))
    (m : Fin (p - 1))
    (hodd : Odd ((if m = i then 1 else 0) + (if m = j then 1 else 0) +
      (if m = k then 1 else 0) + (if m = l then 1 else 0))) :
    ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
      ((a i - b i : ℤ) : ℚ) * ((a j - b j : ℤ) : ℚ) *
        ((a k - b k : ℤ) : ℚ) * ((a l - b l : ℤ) : ℚ) = 0 := by
  let exp (t : Fin (p - 1)) : ℕ :=
    (if t = i then 1 else 0) + (if t = j then 1 else 0) +
      (if t = k then 1 else 0) + (if t = l then 1 else 0)
  let g : Fin (p - 1) → ℤ → ℤ → ℚ := fun t x y => ((x - y : ℤ) : ℚ) ^ exp t
  have hprod : ∀ a b : Fin (p - 1) → ℤ,
      ∏ t, g t (a t) (b t) =
        ((a i - b i : ℤ) : ℚ) * ((a j - b j : ℤ) : ℚ) *
          ((a k - b k : ℤ) : ℚ) * ((a l - b l : ℤ) : ℚ) := by
    intro a b
    have hsplit : ∀ r : Fin (p - 1),
        ∏ t : Fin (p - 1), ((a t - b t : ℤ) : ℚ) ^ (if t = r then 1 else 0) =
          ((a r - b r : ℤ) : ℚ) := by
      intro r
      rw [Finset.prod_eq_single r (fun t _ ht => by simp [ht])
        (fun h => absurd (Finset.mem_univ r) h)]
      simp
    have hrew : ∀ t : Fin (p - 1),
        g t (a t) (b t) =
          ((a t - b t : ℤ) : ℚ) ^ (if t = i then 1 else 0) *
          ((a t - b t : ℤ) : ℚ) ^ (if t = j then 1 else 0) *
          ((a t - b t : ℤ) : ℚ) ^ (if t = k then 1 else 0) *
          ((a t - b t : ℤ) : ℚ) ^ (if t = l then 1 else 0) := by
      intro t
      simp only [g, exp, pow_add]
    simp_rw [hrew, Finset.prod_mul_distrib, hsplit]
  simp_rw [← hprod, sum_sum_box_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ m) (sum_pair_sub_odd N (exp m) hodd)

-- Box sum of `(∑ i, u_i^2) * (∑ j, u_j)^2` equals the box sum of `(∑ i, u_i^2)^2`.
private lemma sum_box_sq_mul_sum_sq (p N : ℕ) :
    ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
      (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ) ^ 2) *
        (∑ j : Fin (p - 1), ((a j - b j : ℤ) : ℚ)) ^ 2 =
      ∑ i : Fin (p - 1), ∑ j : Fin (p - 1),
        ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
          (((a i - b i) ^ 2 * (a j - b j) ^ 2 : ℤ) : ℚ) := by
  have hexp : ∀ a b : Fin (p - 1) → ℤ,
      (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ) ^ 2) *
        (∑ j : Fin (p - 1), ((a j - b j : ℤ) : ℚ)) ^ 2 =
        ∑ i : Fin (p - 1), ∑ j : Fin (p - 1), ∑ k : Fin (p - 1),
          ((a i - b i : ℤ) : ℚ) * ((a i - b i : ℤ) : ℚ) *
            ((a j - b j : ℤ) : ℚ) * ((a k - b k : ℤ) : ℚ) := by
    intro a b
    rw [sq, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hswap2 : ∀ f : Fin (p - 1) → (Fin (p - 1) → ℤ) → (Fin (p - 1) → ℤ) → ℚ,
      ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N, ∑ i : Fin (p - 1), f i a b =
        ∑ i : Fin (p - 1), ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N, f i a b := by
    intro f
    trans ∑ a ∈ cyclotomicBox p N, ∑ i : Fin (p - 1), ∑ b ∈ cyclotomicBox p N, f i a b
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · exact Finset.sum_comm
  simp_rw [hexp]
  rw [hswap2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hswap2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hswap2]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast; ring
  · intro k _ hkj
    refine sum_box_four_prod_zero_of_odd p N i i j k k ?_
    by_cases hki : k = i
    · subst hki; simp only [ite_true, ite_eq_right hkj]; exact ⟨1, rfl⟩
    · simp only [ite_eq_right hki, ite_eq_right hkj, ite_true]; exact odd_one
  · intro h; exact absurd (Finset.mem_univ j) h

-- Box sum of `(∑ i, (a i - b i))^4`.
private lemma sum_box_sum_pow_four (p N : ℕ) (hp : p.Prime) :
    ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
      (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ)) ^ 4 =
      (2 * (N : ℚ) + 1) ^ (2 * (p - 1)) *
        (((p : ℚ) - 1) * (2 / 15 * N * (N + 1) * (8 * N ^ 2 + 8 * N - 1)) +
          3 * ((p : ℚ) - 1) * ((p : ℚ) - 2) * (2 / 3 * N * (N + 1)) ^ 2) := by
  have hexp : ∀ a b : Fin (p - 1) → ℤ,
      (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ)) ^ 4 =
        ∑ i : Fin (p - 1), ∑ j : Fin (p - 1), ∑ k : Fin (p - 1), ∑ l : Fin (p - 1),
          ((a i - b i : ℤ) : ℚ) * ((a j - b j : ℤ) : ℚ) *
            ((a k - b k : ℤ) : ℚ) * ((a l - b l : ℤ) : ℚ) := by
    intro a b
    have h2 : (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ)) ^ 2 =
        ∑ i : Fin (p - 1), ∑ j : Fin (p - 1),
          ((a i - b i : ℤ) : ℚ) * ((a j - b j : ℤ) : ℚ) := by
      rw [sq, Finset.sum_mul_sum]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => by ring
  have hswap2 : ∀ f : Fin (p - 1) → (Fin (p - 1) → ℤ) → (Fin (p - 1) → ℤ) → ℚ,
      ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N, ∑ i : Fin (p - 1), f i a b =
        ∑ i : Fin (p - 1), ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N, f i a b := by
    intro f
    trans ∑ a ∈ cyclotomicBox p N, ∑ i : Fin (p - 1), ∑ b ∈ cyclotomicBox p N, f i a b
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · exact Finset.sum_comm
  simp_rw [hexp]
  rw [hswap2]
  have hpull : ∀ i : Fin (p - 1),
      ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
        ∑ j : Fin (p - 1), ∑ k : Fin (p - 1), ∑ l : Fin (p - 1),
          ((a i - b i : ℤ) : ℚ) * ((a j - b j : ℤ) : ℚ) *
            ((a k - b k : ℤ) : ℚ) * ((a l - b l : ℤ) : ℚ) =
      ∑ j : Fin (p - 1), ∑ k : Fin (p - 1), ∑ l : Fin (p - 1),
        ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
          ((a i - b i : ℤ) : ℚ) * ((a j - b j : ℤ) : ℚ) *
            ((a k - b k : ℤ) : ℚ) * ((a l - b l : ℤ) : ℚ) := by
    intro i
    rw [hswap2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hswap2]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact hswap2 _
  simp_rw [hpull]
  -- Evaluate the inner triple sum for each fixed `i`.
  set M4 : ℚ := (2 * (N : ℚ) + 1) ^ (2 * (p - 1)) *
    (2 / 15 * N * (N + 1) * (8 * N ^ 2 + 8 * N - 1))
  set M22 : ℚ := (2 * (N : ℚ) + 1) ^ (2 * (p - 1)) * (2 / 3 * N * (N + 1)) ^ 2
  have hinner (i : Fin (p - 1)) :
      ∑ j : Fin (p - 1), ∑ k : Fin (p - 1), ∑ l : Fin (p - 1),
        ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
          ((a i - b i : ℤ) : ℚ) * ((a j - b j : ℤ) : ℚ) *
            ((a k - b k : ℤ) : ℚ) * ((a l - b l : ℤ) : ℚ) =
        M4 + 3 * (((p : ℚ) - 2) * M22) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    -- Case 1: `j = i`
    have hji :
        ∑ k : Fin (p - 1), ∑ l : Fin (p - 1),
          ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
            ((a i - b i : ℤ) : ℚ) * ((a i - b i : ℤ) : ℚ) *
              ((a k - b k : ℤ) : ℚ) * ((a l - b l : ℤ) : ℚ) =
          M4 + ((p : ℚ) - 2) * M22 := by
      have hkl : ∀ k : Fin (p - 1),
          ∑ l : Fin (p - 1),
            ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
              ((a i - b i : ℤ) : ℚ) * ((a i - b i : ℤ) : ℚ) *
                ((a k - b k : ℤ) : ℚ) * ((a l - b l : ℤ) : ℚ) =
            if k = i then M4 else M22 := by
        intro k
        rw [Finset.sum_eq_single k]
        · by_cases hki : k = i
          · subst hki
            simp only [ite_true, M4]
            rw [← sum_box_pow_four p N k]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          · simp only [ite_eq_right hki, M22]
            rw [← sum_box_sq_mul_sq_of_ne p N (Ne.symm hki)]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        · intro l _ hlk
          refine sum_box_four_prod_zero_of_odd p N i i k l l ?_
          by_cases hli : l = i
          · subst hli; simp only [ite_true, ite_eq_right hlk]; exact ⟨1, rfl⟩
          · simp only [ite_eq_right hli, ite_eq_right hlk, ite_true]; exact odd_one
        · intro h; exact absurd (Finset.mem_univ k) h
      simp_rw [hkl]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [ite_true]
      have hne : ∑ k ∈ Finset.univ.erase i, (if k = i then M4 else M22) =
          ((p : ℚ) - 2) * M22 := by
        have hcongr : ∑ k ∈ Finset.univ.erase i, (if k = i then M4 else M22) =
            ∑ _k ∈ Finset.univ.erase i, M22 :=
          Finset.sum_congr rfl fun k hk => ite_eq_right (Finset.mem_erase.mp hk).1
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hp2 : 2 ≤ p := hp.two_le
        rw [show p - 1 - 1 = p - 2 by omega, Nat.cast_sub hp2]
        simp
      rw [hne]
    -- Case 2: `j ≠ i`
    have hjne :
        ∑ j ∈ Finset.univ.erase i, ∑ k : Fin (p - 1), ∑ l : Fin (p - 1),
          ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
            ((a i - b i : ℤ) : ℚ) * ((a j - b j : ℤ) : ℚ) *
              ((a k - b k : ℤ) : ℚ) * ((a l - b l : ℤ) : ℚ) =
          2 * (((p : ℚ) - 2) * M22) := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          ∑ k : Fin (p - 1), ∑ l : Fin (p - 1),
            ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
              ((a i - b i : ℤ) : ℚ) * ((a j - b j : ℤ) : ℚ) *
                ((a k - b k : ℤ) : ℚ) * ((a l - b l : ℤ) : ℚ) = 2 * M22 := by
        intro j hj
        have hji_ne : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hjmem : j ∈ Finset.univ.erase i := hj
        rw [← Finset.add_sum_erase _ _ hjmem]
        -- Subcase 2a: `k = i` forces `l = j`
        have hki_sum :
            ∑ l : Fin (p - 1),
              ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
                ((a i - b i : ℤ) : ℚ) * ((a j - b j : ℤ) : ℚ) *
                  ((a i - b i : ℤ) : ℚ) * ((a l - b l : ℤ) : ℚ) = M22 := by
          rw [Finset.sum_eq_single j]
          · simp only [M22]
            rw [← sum_box_sq_mul_sq_of_ne p N hji_ne.symm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          · intro l _ hlj
            refine sum_box_four_prod_zero_of_odd p N i j i l j ?_
            simp [hji_ne, hlj.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
        -- Subcase 2b: `k = j` forces `l = i`
        have hkj_sum :
            ∑ l : Fin (p - 1),
              ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
                ((a i - b i : ℤ) : ℚ) * ((a j - b j : ℤ) : ℚ) *
                  ((a j - b j : ℤ) : ℚ) * ((a l - b l : ℤ) : ℚ) = M22 := by
          rw [Finset.sum_eq_single i]
          · simp only [M22]
            rw [← sum_box_sq_mul_sq_of_ne p N hji_ne.symm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          · intro l _ hli
            refine sum_box_four_prod_zero_of_odd p N i j j l i ?_
            simp [hji_ne.symm, hli.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
        -- Subcase 2c: `k ∉ {i, j}` always gives `0`
        have hk_other :
            ∑ k ∈ (Finset.univ.erase i).erase j, ∑ l : Fin (p - 1),
              ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
                ((a i - b i : ℤ) : ℚ) * ((a j - b j : ℤ) : ℚ) *
                  ((a k - b k : ℤ) : ℚ) * ((a l - b l : ℤ) : ℚ) = 0 := by
          refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l _ => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
          by_cases hli : l = i
          · rw [hli]
            refine sum_box_four_prod_zero_of_odd p N i j k i k ?_
            simp [hki, hkj]
          · refine sum_box_four_prod_zero_of_odd p N i j k l i ?_
            simp [hji_ne.symm, hki.symm, Ne.symm hli]
        rw [hki_sum, hkj_sum, hk_other, add_zero]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hp2 : 2 ≤ p := hp.two_le
      rw [show p - 1 - 1 = p - 2 by omega, Nat.cast_sub hp2]
      push_cast
      ring
    rw [hji, hjne]
    ring
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  simp only [M4, M22]
  ring

private lemma dist_sq_eq_lattice_sub (hp : p.Prime) (a b : Fin (p - 1) → ℤ) :
    cyclotomicTraceDist p (cyclotomicLatticePoint K a) (cyclotomicLatticePoint K b) ^ 2 =
      ((((p : ℚ) ^ 2 * ∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ) ^ 2 -
        (p + 1) * (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ)) ^ 2 : ℚ)) : ℝ) := by
  have hsub : cyclotomicLatticePoint K a - cyclotomicLatticePoint K b =
      ∑ i, ((((a i - b i : ℤ) : ℚ)) : K) * zeta p ℚ K ^ (i.val + 1) := by
    unfold cyclotomicLatticePoint
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_mul, ← Int.cast_sub, Rat.cast_intCast]
  have hsq : cyclotomicTraceDist p (cyclotomicLatticePoint K a) (cyclotomicLatticePoint K b) ^ 2 =
      (cyclotomicTraceNormSq p (cyclotomicLatticePoint K a - cyclotomicLatticePoint K b) : ℝ) := by
    unfold cyclotomicTraceDist cyclotomicTraceNorm
    rw [Real.sq_sqrt]
    unfold cyclotomicTraceNormSq
    rw [Rat.cast_sum]
    exact Finset.sum_nonneg fun j _ => by rw [Rat.cast_pow]; exact sq_nonneg _
  rw [hsq, hsub]
  congr 1
  have heq := (cyclotomicTraceNormSq_eq_and_ge (K := K) hp
    (fun i => ((a i - b i : ℤ) : ℚ))).1
  have htr := trace_sum_mul_zeta_pow_succ (K := K) hp (fun i => ((a i - b i : ℤ) : ℚ))
  rw [heq, htr]
  ring

end Helpers

/-- **Fourth-power sum of coordinate differences over a box.** Let $p$ be a prime and $N$ a
natural number, and let $B(p, N)$ be the set of integer vectors $a = (a_1, \dots, a_{p-1})$
with $|a_i| \le N$ for all $i$. Then
$$\sum_{i=1}^{p-1} \sum_{j=1}^{p-1} \sum_{a, b \in B(p, N)} (a_i - b_i)^2 (a_j - b_j)^2 =
(2N+1)^{2(p-1)} \cdot \tfrac{2}{45} N (N+1) (p-1) (10N^2 p + 4N^2 + 10Np + 4N - 3).$$

This corrects the paper's printed right side, which omits the factor $(2N+1)^{2(p-1)}$: for
$p = 3$ and $N = 1$ the sum is $936$, while the printed right side is $104/9$. The paper's own
proof carries the factors $(2N+1)^{2p-4}$ and $(2N+1)^{2p-6}$ in its pieces (10) and (11), and
combining them gives the value above; the printed formula is the sum divided by
$|B(p, N)|^2 = (2N+1)^{2(p-1)}$. The paper takes $p$ an odd prime; here only $p$ prime is
assumed.

Source: Saettone, Zaharescu and Zhang, *On a Special Metric in Cyclotomic Fields*,
INTEGERS 25 (2025), Article A10, Lemma 5 (`integers-2025-A10-lem-5`). -/
public theorem sum_sq_sub_mul_sq_sub_box (p : ℕ) (hp : p.Prime) (N : ℕ) :
    ∑ i : Fin (p - 1), ∑ j : Fin (p - 1),
      ∑ a ∈ Fintype.piFinset (fun _ : Fin (p - 1) => Finset.Icc (-(N : ℤ)) N),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin (p - 1) => Finset.Icc (-(N : ℤ)) N),
          (((a i - b i) ^ 2 * (a j - b j) ^ 2 : ℤ) : ℚ) =
      (2 * N + 1) ^ (2 * (p - 1)) * (2 / 45 * N * (N + 1) * ((p : ℚ) - 1) *
        (10 * N ^ 2 * p + 4 * N ^ 2 + 10 * N * p + 4 * N - 3)) := by
  change ∑ i : Fin (p - 1), ∑ j : Fin (p - 1),
      ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
        (((a i - b i) ^ 2 * (a j - b j) ^ 2 : ℤ) : ℚ) = _
  set M4 : ℚ := (2 * (N : ℚ) + 1) ^ (2 * (p - 1)) *
    (2 / 15 * N * (N + 1) * (8 * N ^ 2 + 8 * N - 1))
  set M22 : ℚ := (2 * (N : ℚ) + 1) ^ (2 * (p - 1)) * (2 / 3 * N * (N + 1)) ^ 2
  have hterm (i j : Fin (p - 1)) :
      ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
        (((a i - b i) ^ 2 * (a j - b j) ^ 2 : ℤ) : ℚ) = if j = i then M4 else M22 := by
    by_cases hji : j = i
    · subst hji
      simp only [ite_true, M4]
      rw [← sum_box_pow_four p N j]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      push_cast; ring
    · simp only [ite_eq_right hji, M22]
      rw [← sum_box_sq_mul_sq_of_ne p N (Ne.symm hji)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      push_cast; ring
  simp_rw [hterm]
  have hinner (i : Fin (p - 1)) :
      ∑ j : Fin (p - 1), (if j = i then M4 else M22) = M4 + ((p : ℚ) - 2) * M22 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [ite_true]
    have hcongr : ∑ j ∈ Finset.univ.erase i, (if j = i then M4 else M22) =
        ∑ _j ∈ Finset.univ.erase i, M22 :=
      Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp2 : 2 ≤ p := hp.two_le
    rw [show p - 1 - 1 = p - 2 by omega, Nat.cast_sub hp2]
    push_cast
    ring
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  simp only [M4, M22]
  ring

/-- **Fourth moment of the trace distance on the cyclotomic box.** Let $p$ be a prime, let $N$ be
a natural number, and let $K$ be a field generated over $\mathbb{Q}$ by a primitive $p$-th root of
unity, with fixed primitive $p$-th root of unity $\omega \in K$. Let $M_4(p, N)$ be the fourth
moment of the trace metric $d$ of $K$ over the box $B(p, N)$: the average of
$d(\alpha_a, \alpha_b)^4$ over all pairs $(a, b)$ of integer vectors in $\mathbb{Z}^{p-1}$ whose
coordinates lie in $[-N, N]$, where $\alpha_a = a_1 \omega + \dots + a_{p-1} \omega^{p-1}$ and
$d(\alpha, \beta)^2 = \sum_{j=1}^{p-1} \mathrm{Tr}_{K/\mathbb{Q}}((\alpha - \beta) \omega^j)^2$.
Then
$$
M_4(p, N) = \frac{2}{45} N (N + 1) (p - 1) \bigl( (2 N^2 + 2 N)
(5 p^5 - 8 p^4 + p^3 + 8 p^2 - 21 p - 18) - 3 (p^2 - p - 1)^2 \bigr).
$$

The asymptotic form $M_4(p, N) = \frac{4}{9} p^6 N^4 + O(p^5 N^4 + p^6 N^3)$ follows from this
exact formula.

Source: Saettone, Zaharescu and Zhang, *On a Special Metric in Cyclotomic Fields*,
INTEGERS 25 (2025), Article A10, Lemma 6 (`integers-2025-A10-lem-6`). -/
public theorem cyclotomicDistMoment_four (hp : p.Prime) (N : ℕ) :
    cyclotomicDistMoment p K N 4 = 2 / 45 * N * (N + 1) * (p - 1) *
      ((2 * (N : ℝ) ^ 2 + 2 * N) * (5 * p ^ 5 - 8 * p ^ 4 + p ^ 3 + 8 * p ^ 2 - 21 * p - 18) -
        3 * ((p : ℝ) ^ 2 - p - 1) ^ 2) := by
  have hpow4 : ∀ a b : Fin (p - 1) → ℤ,
      cyclotomicTraceDist p (cyclotomicLatticePoint K a) (cyclotomicLatticePoint K b) ^ 4 =
        ((((p : ℚ) ^ 2 * ∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ) ^ 2 -
          (p + 1) * (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ)) ^ 2) ^ 2 : ℚ) : ℝ) := by
    intro a b
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, dist_sq_eq_lattice_sub (K := K) hp a b, Rat.cast_pow]
  have hQ :
      ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
        ((p : ℚ) ^ 2 * ∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ) ^ 2 -
          (p + 1) * (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ)) ^ 2) ^ 2 =
      (2 * (N : ℚ) + 1) ^ (2 * (p - 1)) * (2 / 45 * N * (N + 1) * ((p : ℚ) - 1) *
        ((2 * (N : ℚ) ^ 2 + 2 * N) *
          (5 * p ^ 5 - 8 * p ^ 4 + p ^ 3 + 8 * p ^ 2 - 21 * p - 18) -
          3 * ((p : ℚ) ^ 2 - p - 1) ^ 2)) := by
    have hexp : ∀ a b : Fin (p - 1) → ℤ,
        ((p : ℚ) ^ 2 * ∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ) ^ 2 -
          (p + 1) * (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ)) ^ 2) ^ 2 =
        (p : ℚ) ^ 4 * (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ) ^ 2) ^ 2 -
          2 * (p : ℚ) ^ 2 * (p + 1) * ((∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ) ^ 2) *
            (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ)) ^ 2) +
          (p + 1) ^ 2 * (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ)) ^ 4 := fun a b => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hA :
        ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
          (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ) ^ 2) ^ 2 =
        (2 * (N : ℚ) + 1) ^ (2 * (p - 1)) * (2 / 45 * N * (N + 1) * ((p : ℚ) - 1) *
          (10 * N ^ 2 * p + 4 * N ^ 2 + 10 * N * p + 4 * N - 3)) := by
      rw [← sum_sq_sub_mul_sq_sub_box p hp N]
      change _ = ∑ i : Fin (p - 1), ∑ j : Fin (p - 1),
        ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
          (((a i - b i) ^ 2 * (a j - b j) ^ 2 : ℤ) : ℚ)
      have hsq : ∀ a b : Fin (p - 1) → ℤ,
          (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ) ^ 2) ^ 2 =
            ∑ i : Fin (p - 1), ∑ j : Fin (p - 1),
              (((a i - b i) ^ 2 * (a j - b j) ^ 2 : ℤ) : ℚ) := by
        intro a b
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
      have hswap2 : ∀ f : Fin (p - 1) → (Fin (p - 1) → ℤ) → (Fin (p - 1) → ℤ) → ℚ,
          ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N, ∑ i : Fin (p - 1), f i a b =
            ∑ i : Fin (p - 1), ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N, f i a b := by
        intro f
        trans ∑ a ∈ cyclotomicBox p N, ∑ i : Fin (p - 1), ∑ b ∈ cyclotomicBox p N, f i a b
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · exact Finset.sum_comm
      simp_rw [hsq]
      rw [hswap2]
      refine Finset.sum_congr rfl fun i _ => hswap2 _
    have hB :
        ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
          (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ) ^ 2) *
            (∑ i : Fin (p - 1), ((a i - b i : ℤ) : ℚ)) ^ 2 =
        (2 * (N : ℚ) + 1) ^ (2 * (p - 1)) * (2 / 45 * N * (N + 1) * ((p : ℚ) - 1) *
          (10 * N ^ 2 * p + 4 * N ^ 2 + 10 * N * p + 4 * N - 3)) := by
      rw [sum_box_sq_mul_sum_sq p N]
      exact sum_sq_sub_mul_sq_sub_box p hp N
    rw [hA, hB, sum_box_sum_pow_four p N hp]
    ring
  unfold cyclotomicDistMoment
  simp_rw [hpow4, ← Rat.cast_sum]
  rw [hQ]
  have hcard : ((cyclotomicBox p N).card : ℝ) ^ 2 = (2 * (N : ℝ) + 1) ^ (2 * (p - 1)) := by
    rw [card_cyclotomicBox_eq]
    push_cast
    rw [← pow_mul, mul_comm (p - 1) 2]
  have hne : (2 * (N : ℝ) + 1) ^ (2 * (p - 1)) ≠ 0 := by positivity
  rw [hcard]
  push_cast
  rw [mul_div_cancel_left₀ _ hne]

/-- **Variance bound for squared trace distances in the box.** There is a real number $C$
such that the following holds for every prime $p$, every integer $N \ge 1$ and every $p$-th
cyclotomic extension $K$ of $\mathbb{Q}$. Let $\omega$ be the chosen primitive $p$-th root of
unity in $K$, let $d$ be the trace distance on $K$, and let $B(p, N)$ be the set of integer
vectors $a = (a_1, \dots, a_{p-1})$ with $|a_i| \le N$ for all $i$, where $a$ stands for the
point $a_1 \omega + \dots + a_{p-1} \omega^{p-1}$ of $K$. Then
$$R(p, N) = \frac{1}{|B(p, N)|^2} \sum_{\alpha, \beta \in B(p, N)}
\left( d(\alpha, \beta)^2 - \tfrac{2}{3} p^3 N^2 \right)^2 \le
C \left( p^5 N^4 + p^6 N^3 \right).$$

Source: Saettone, Zaharescu and Zhang, *On a Special Metric in Cyclotomic Fields*,
INTEGERS 25 (2025), Article A10, Lemma 7 (`integers-2025-A10-lem-7`). -/
public theorem exists_cyclotomicDist_variance_le :
    ∃ C : ℝ, ∀ p N : ℕ, ∀ (_ : NeZero p) (K : Type) [Field K] [CharZero K]
      [IsCyclotomicExtension {p} ℚ K], p.Prime → 1 ≤ N →
      (∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
          (cyclotomicTraceDist p (cyclotomicLatticePoint K a) (cyclotomicLatticePoint K b) ^ 2 -
            2 / 3 * (p : ℝ) ^ 3 * N ^ 2) ^ 2) / ((cyclotomicBox p N).card : ℝ) ^ 2 ≤
        C * ((p : ℝ) ^ 5 * N ^ 4 + (p : ℝ) ^ 6 * N ^ 3) := by
  refine ⟨15, fun p N _ K _ _ _ hp hN => ?_⟩
  have hcard_pos : (0 : ℝ) < ((cyclotomicBox p N).card : ℝ) ^ 2 := by
    rw [card_cyclotomicBox_eq]
    push_cast
    positivity
  have hcard_ne : ((cyclotomicBox p N).card : ℝ) ^ 2 ≠ 0 := hcard_pos.ne'
  set μ : ℝ := 2 / 3 * (p : ℝ) ^ 3 * N ^ 2
  have hexpand :
      (∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
          (cyclotomicTraceDist p (cyclotomicLatticePoint K a)
              (cyclotomicLatticePoint K b) ^ 2 - μ) ^ 2) / ((cyclotomicBox p N).card : ℝ) ^ 2 =
        cyclotomicDistMoment p K N 4 - 2 * μ * cyclotomicDistMoment p K N 2 + μ ^ 2 := by
    have hterm : ∀ a b : Fin (p - 1) → ℤ,
        (cyclotomicTraceDist p (cyclotomicLatticePoint K a)
            (cyclotomicLatticePoint K b) ^ 2 - μ) ^ 2 =
          cyclotomicTraceDist p (cyclotomicLatticePoint K a) (cyclotomicLatticePoint K b) ^ 4 -
            2 * μ * cyclotomicTraceDist p (cyclotomicLatticePoint K a)
              (cyclotomicLatticePoint K b) ^ 2 + μ ^ 2 := fun a b => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    unfold cyclotomicDistMoment
    have hcard_ne' : ((cyclotomicBox p N).card : ℝ) ≠ 0 := by
      rw [card_cyclotomicBox_eq]; push_cast; positivity
    field_simp [hcard_ne']
  rw [hexpand, cyclotomicDistMoment_four (K := K) hp N,
    cyclotomicDistMoment_two (K := K) hp N]
  have hP1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hM1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set P : ℝ := (p : ℝ)
  set M : ℝ := (N : ℝ)
  have hP0 : 0 ≤ P := by positivity
  have hM0 : 0 ≤ M := by positivity
  have h54_0 : 0 ≤ P ^ 5 * M ^ 4 := by positivity
  have h63_0 : 0 ≤ P ^ 6 * M ^ 3 := by positivity
  have hmon : ∀ a b : ℕ, a ≤ 5 → b ≤ 4 → P ^ a * M ^ b ≤ P ^ 5 * M ^ 4 := fun a b ha hb =>
    mul_le_mul (pow_le_pow_right₀ hP1 ha) (pow_le_pow_right₀ hM1 hb) (by positivity) (by positivity)
  have h62 : P ^ 6 * M ^ 2 ≤ P ^ 6 * M ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (by decide)) (by positivity)
  have h54 := hmon 5 4 (by decide) (by decide)
  have h44 := hmon 4 4 (by decide) (by decide)
  have h43 := hmon 4 3 (by decide) (by decide)
  have h42 := hmon 4 2 (by decide) (by decide)
  have h41 := hmon 4 1 (by decide) (by decide)
  have h33 := hmon 3 3 (by decide) (by decide)
  have h32 := hmon 3 2 (by decide) (by decide)
  have h14 := hmon 1 4 (by decide) (by decide)
  have h13 := hmon 1 3 (by decide) (by decide)
  have h12 := hmon 1 2 (by decide) (by decide)
  have h11 := hmon 1 1 (by decide) (by decide)
  have h04 := hmon 0 4 (by decide) (by decide)
  have h03 := hmon 0 3 (by decide) (by decide)
  have h02 := hmon 0 2 (by decide) (by decide)
  have h01 := hmon 0 1 (by decide) (by decide)
  have hR_eq :
      2 / 45 * M * (M + 1) * (P - 1) *
          ((2 * M ^ 2 + 2 * M) *
            (5 * P ^ 5 - 8 * P ^ 4 + P ^ 3 + 8 * P ^ 2 - 21 * P - 18) -
            3 * (P ^ 2 - P - 1) ^ 2) -
        2 * μ * (2 / 3 * (P ^ 3 - 2 * P ^ 2 + 1) * M * (M + 1)) + μ ^ 2 =
      (4 / 9 * (P ^ 6 * M ^ 2) +
        28 / 45 * (P ^ 5 * M ^ 4) +
        4 / 5 * (P ^ 4 * M ^ 4) + 8 / 5 * (P ^ 4 * M ^ 3) +
        6 / 5 * (P ^ 4 * M ^ 2) + 2 / 5 * (P ^ 4 * M ^ 1) +
        16 / 45 * (P ^ 3 * M ^ 3) + 22 / 45 * (P ^ 3 * M ^ 2) +
        4 / 15 * (P ^ 1 * M ^ 4) + 8 / 15 * (P ^ 1 * M ^ 3) +
        2 / 5 * (P ^ 1 * M ^ 2) + 2 / 15 * (P ^ 1 * M ^ 1) +
        8 / 5 * (P ^ 0 * M ^ 4) + 16 / 5 * (P ^ 0 * M ^ 3) +
        26 / 15 * (P ^ 0 * M ^ 2) + 2 / 15 * (P ^ 0 * M ^ 1)) -
      (8 / 15 * (P ^ 5 * M ^ 3) + 58 / 45 * (P ^ 5 * M ^ 2) + 2 / 15 * (P ^ 5 * M) +
        4 / 15 * (P ^ 3 * M ^ 4) + 2 / 15 * (P ^ 3 * M) +
        116 / 45 * (P ^ 2 * M ^ 4) + 232 / 45 * (P ^ 2 * M ^ 3) +
        134 / 45 * (P ^ 2 * M ^ 2) + 2 / 5 * (P ^ 2 * M)) := by
    simp only [μ, P, M]
    ring
  rw [hR_eq]
  have hneg_nonneg :
      0 ≤ 8 / 15 * (P ^ 5 * M ^ 3) + 58 / 45 * (P ^ 5 * M ^ 2) + 2 / 15 * (P ^ 5 * M) +
        4 / 15 * (P ^ 3 * M ^ 4) + 2 / 15 * (P ^ 3 * M) +
        116 / 45 * (P ^ 2 * M ^ 4) + 232 / 45 * (P ^ 2 * M ^ 3) +
        134 / 45 * (P ^ 2 * M ^ 2) + 2 / 5 * (P ^ 2 * M) := by positivity
  linarith

/-- **Concentration of trace distances in the box, quantitative form.** There is a real
number $C$ such that the following holds for every real $\varepsilon > 0$, every prime $p$,
every integer $N \ge 1$ and every $p$-th cyclotomic extension $K$ of $\mathbb{Q}$. Let $\omega$
be the chosen primitive $p$-th root of unity in $K$, let $d$ be the trace distance on $K$, and
let $B(p, N)$ be the set of integer vectors $a = (a_1, \dots, a_{p-1})$ with $|a_i| \le N$ for
all $i$, where $a$ stands for the point $a_1 \omega + \dots + a_{p-1} \omega^{p-1}$ of $K$.
Among all pairs $(\alpha, \beta) \in B(p, N)^2$, the proportion of pairs with
$$\left| \frac{d(\alpha, \beta)}{2 N p^{3/2}} - \frac{1}{\sqrt{6}} \right| > \varepsilon$$
is at most $C \varepsilon^{-2} (1/p + 1/N)$.

The paper takes $p$ odd; here $p = 2$ is allowed. The paper also shows that $C$ is
effectively computable; only its existence is stated here.

Source: Saettone, Zaharescu and Zhang, *On a Special Metric in Cyclotomic Fields*,
INTEGERS 25 (2025), Article A10, Theorem 5 (`integers-2025-A10-thm-5`). -/
public theorem exists_cyclotomicBox_deviation_le :
    ∃ C : ℝ, ∀ ε > (0 : ℝ), ∀ p N : ℕ, ∀ (_ : NeZero p) (K : Type) [Field K] [CharZero K]
      [IsCyclotomicExtension {p} ℚ K], p.Prime → 1 ≤ N →
      ((((cyclotomicBox p N ×ˢ cyclotomicBox p N).filter fun ab =>
          ε < |cyclotomicTraceDist p (cyclotomicLatticePoint K ab.1)
              (cyclotomicLatticePoint K ab.2) /
            (2 * N * (p * √(p : ℝ))) - 1 / √6|).card : ℝ)) /
        ((cyclotomicBox p N).card : ℝ) ^ 2 ≤ C / ε ^ 2 * (1 / p + 1 / N) := by
  obtain ⟨C₀, hC₀⟩ := exists_cyclotomicDist_variance_le
  refine ⟨3 / 8 * max C₀ 0, fun ε hε p N hne K _ _ _ hp hN => ?_⟩
  have hPpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcard_pos : (0 : ℝ) < ((cyclotomicBox p N).card : ℝ) ^ 2 := by
    rw [card_cyclotomicBox_eq]; push_cast; positivity
  set L : ℝ := 2 * (N : ℝ) * ((p : ℝ) * √(p : ℝ))
  have hLpos : 0 < L := by positivity
  have hLsq : L ^ 2 = 4 * (p : ℝ) ^ 3 * (N : ℝ) ^ 2 := by
    simp only [L]
    have hsq : √(p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hPpos.le
    calc
      (2 * (N : ℝ) * ((p : ℝ) * √(p : ℝ))) ^ 2 =
          4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * √(p : ℝ) ^ 2 := by ring
      _ = 4 * (p : ℝ) ^ 3 * (N : ℝ) ^ 2 := by rw [hsq]; ring
  set E := (cyclotomicBox p N ×ˢ cyclotomicBox p N).filter fun ab =>
    ε < |cyclotomicTraceDist p (cyclotomicLatticePoint K ab.1)
        (cyclotomicLatticePoint K ab.2) / L - 1 / √6|
  have hthr : ∀ ab ∈ E,
      8 / 3 * ε ^ 2 * (p : ℝ) ^ 6 * (N : ℝ) ^ 4 ≤
        (cyclotomicTraceDist p (cyclotomicLatticePoint K ab.1)
            (cyclotomicLatticePoint K ab.2) ^ 2 - 2 / 3 * (p : ℝ) ^ 3 * (N : ℝ) ^ 2) ^ 2 := by
    intro ab hab
    have hgt : ε < |cyclotomicTraceDist p (cyclotomicLatticePoint K ab.1)
        (cyclotomicLatticePoint K ab.2) / L - 1 / √6| := (Finset.mem_filter.mp hab).2
    set X : ℝ := cyclotomicTraceDist p (cyclotomicLatticePoint K ab.1)
      (cyclotomicLatticePoint K ab.2)
    have hX0 : 0 ≤ X := Real.sqrt_nonneg _
    have hsum_ge : 1 / √6 ≤ X / L + 1 / √6 := by
      have : 0 ≤ X / L := div_nonneg hX0 hLpos.le
      linarith
    have hmul : ε * (1 / √6) ≤ |X / L - 1 / √6| * (X / L + 1 / √6) :=
      mul_le_mul hgt.le hsum_ge (by positivity) (abs_nonneg _)
    have hdiff_eq : |X / L - 1 / √6| * (X / L + 1 / √6) = |X ^ 2 / L ^ 2 - 1 / 6| := by
      rw [← abs_of_nonneg (show 0 ≤ X / L + 1 / √6 by positivity), ← abs_mul]
      congr 1
      rw [show (X / L - 1 / √6) * (X / L + 1 / √6) = (X / L) ^ 2 - (1 / √6) ^ 2 by ring,
        div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    rw [hdiff_eq] at hmul
    have hsq_le : (ε * (1 / √6)) ^ 2 ≤ (X ^ 2 / L ^ 2 - 1 / 6) ^ 2 := by
      rw [← sq_abs (X ^ 2 / L ^ 2 - 1 / 6)]
      exact pow_le_pow_left₀ (by positivity) hmul 2
    have h6 : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hmulL : (ε * (1 / √6)) ^ 2 * L ^ 4 ≤ (X ^ 2 / L ^ 2 - 1 / 6) ^ 2 * L ^ 4 :=
      mul_le_mul_of_nonneg_right hsq_le (by positivity)
    have hlhs : (ε * (1 / √6)) ^ 2 * L ^ 4 = 8 / 3 * ε ^ 2 * (p : ℝ) ^ 6 * (N : ℝ) ^ 4 := by
      rw [show L ^ 4 = (L ^ 2) ^ 2 by ring, hLsq]
      field_simp
      rw [h6]
      ring
    have hrhs : (X ^ 2 / L ^ 2 - 1 / 6) ^ 2 * L ^ 4 =
        (X ^ 2 - 2 / 3 * (p : ℝ) ^ 3 * (N : ℝ) ^ 2) ^ 2 := by
      have hL2ne : L ^ 2 ≠ 0 := by positivity
      calc
        (X ^ 2 / L ^ 2 - 1 / 6) ^ 2 * L ^ 4 = ((X ^ 2 / L ^ 2 - 1 / 6) * L ^ 2) ^ 2 := by ring
        _ = (X ^ 2 - L ^ 2 / 6) ^ 2 := by field_simp [hL2ne]
        _ = (X ^ 2 - 2 / 3 * (p : ℝ) ^ 3 * (N : ℝ) ^ 2) ^ 2 := by rw [hLsq]; ring
    linarith
  have hmarkov :
      (E.card : ℝ) * (8 / 3 * ε ^ 2 * (p : ℝ) ^ 6 * (N : ℝ) ^ 4) ≤
        ∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
          (cyclotomicTraceDist p (cyclotomicLatticePoint K a)
              (cyclotomicLatticePoint K b) ^ 2 - 2 / 3 * (p : ℝ) ^ 3 * (N : ℝ) ^ 2) ^ 2 := by
    calc
      (E.card : ℝ) * (8 / 3 * ε ^ 2 * (p : ℝ) ^ 6 * (N : ℝ) ^ 4) =
          ∑ _ab ∈ E, (8 / 3 * ε ^ 2 * (p : ℝ) ^ 6 * (N : ℝ) ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ab ∈ E, (cyclotomicTraceDist p (cyclotomicLatticePoint K ab.1)
            (cyclotomicLatticePoint K ab.2) ^ 2 - 2 / 3 * (p : ℝ) ^ 3 * (N : ℝ) ^ 2) ^ 2 :=
        Finset.sum_le_sum hthr
      _ ≤ ∑ ab ∈ cyclotomicBox p N ×ˢ cyclotomicBox p N,
            (cyclotomicTraceDist p (cyclotomicLatticePoint K ab.1)
              (cyclotomicLatticePoint K ab.2) ^ 2 - 2 / 3 * (p : ℝ) ^ 3 * (N : ℝ) ^ 2) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ = _ := Finset.sum_product ..
  have hvar := hC₀ p N hne K hp hN
  have hvar' :
      (∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
          (cyclotomicTraceDist p (cyclotomicLatticePoint K a)
              (cyclotomicLatticePoint K b) ^ 2 - 2 / 3 * (p : ℝ) ^ 3 * (N : ℝ) ^ 2) ^ 2) /
        ((cyclotomicBox p N).card : ℝ) ^ 2 ≤
        max C₀ 0 * ((p : ℝ) ^ 5 * (N : ℝ) ^ 4 + (p : ℝ) ^ 6 * (N : ℝ) ^ 3) :=
    hvar.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
  have hdiv :
      (E.card : ℝ) / ((cyclotomicBox p N).card : ℝ) ^ 2 *
          (8 / 3 * ε ^ 2 * (p : ℝ) ^ 6 * (N : ℝ) ^ 4) ≤
        max C₀ 0 * ((p : ℝ) ^ 5 * (N : ℝ) ^ 4 + (p : ℝ) ^ 6 * (N : ℝ) ^ 3) := by
    calc
      (E.card : ℝ) / ((cyclotomicBox p N).card : ℝ) ^ 2 *
          (8 / 3 * ε ^ 2 * (p : ℝ) ^ 6 * (N : ℝ) ^ 4) =
          ((E.card : ℝ) * (8 / 3 * ε ^ 2 * (p : ℝ) ^ 6 * (N : ℝ) ^ 4)) /
            ((cyclotomicBox p N).card : ℝ) ^ 2 := by ring
      _ ≤ (∑ a ∈ cyclotomicBox p N, ∑ b ∈ cyclotomicBox p N,
            (cyclotomicTraceDist p (cyclotomicLatticePoint K a)
              (cyclotomicLatticePoint K b) ^ 2 - 2 / 3 * (p : ℝ) ^ 3 * (N : ℝ) ^ 2) ^ 2) /
            ((cyclotomicBox p N).card : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hmarkov hcard_pos.le
      _ ≤ max C₀ 0 * ((p : ℝ) ^ 5 * (N : ℝ) ^ 4 + (p : ℝ) ^ 6 * (N : ℝ) ^ 3) := hvar'
  have hdenom_pos : 0 < 8 / 3 * ε ^ 2 * (p : ℝ) ^ 6 * (N : ℝ) ^ 4 := by positivity
  rw [← le_div_iff₀ hdenom_pos] at hdiv
  refine hdiv.trans (le_of_eq ?_)
  field_simp [hPpos.ne', hNpos.ne', hε.ne']

/-- **Almost all pairs in the cyclotomic box are nearly equidistant.** For every real
$\varepsilon > 0$ there is a natural number $A$ with the following property. Let $p$ be a prime
and $N$ a natural number with $p > A$ and $N > A$, and let $K$ be a field generated over
$\mathbb{Q}$ by a primitive $p$-th root of unity, with fixed primitive $p$-th root of unity
$\omega \in K$. Let $d(\alpha, \beta) = \lVert \alpha - \beta \rVert$ be the trace metric on $K$,
where $\lVert \gamma \rVert \ge 0$ and
$\lVert \gamma \rVert^2 = \sum_{j=1}^{p-1} \operatorname{Tr}_{K/\mathbb{Q}}(\gamma \omega^j)^2$.
Let $B(p, N)$ be the set of integer vectors $a = (a_1, \dots, a_{p-1})$ with $-N \le a_i \le N$
for all $i$, and write $\alpha_a = a_1 \omega + \dots + a_{p-1} \omega^{p-1}$. Then fewer than
$\varepsilon \lvert B(p, N) \rvert^2$ pairs $(a, b) \in B(p, N)^2$ satisfy
$$
\left| \frac{d(\alpha_a, \alpha_b)}{2 N p \sqrt{p - 1}} - \frac{1}{\sqrt{6}} \right| > \varepsilon.
$$

The constant $A$ depends only on $\varepsilon$; it is not claimed to be effectively computable.

Source: Saettone, Zaharescu and Zhang, *On a Special Metric in Cyclotomic Fields*,
INTEGERS 25 (2025), Article A10, Theorem 1 (`integers-2025-A10-thm-1`). -/
public theorem cyclotomicBox_almost_equidistant :
    ∀ ε > (0 : ℝ), ∃ A : ℕ, ∀ p N : ℕ, ∀ (_ : NeZero p) (K : Type) [Field K] [CharZero K]
      [IsCyclotomicExtension {p} ℚ K], p.Prime → A < p → A < N →
      ((((cyclotomicBox p N ×ˢ cyclotomicBox p N).filter fun ab =>
          ε < |cyclotomicTraceDist p (cyclotomicLatticePoint K ab.1)
              (cyclotomicLatticePoint K ab.2) /
            (2 * N * p * √(p - 1 : ℝ)) - 1 / √6|).card : ℝ)) <
        ε * ((cyclotomicBox p N).card : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := exists_cyclotomicBox_deviation_le
  intro ε hε
  set C' : ℝ := max C 0 + 1
  have hC'pos : 0 < C' := by positivity
  refine ⟨Nat.ceil (32 * C' / ε ^ 3 + 2 / ε + 2), fun p N hne K _ _ _ hp hpA hNA => ?_⟩
  have hA_le_p : 32 * C' / ε ^ 3 + 2 / ε + 2 < (p : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hpA)
  have hA_le_N : 32 * C' / ε ^ 3 + 2 / ε + 2 < (N : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hNA)
  have hN1 : 1 ≤ N := by
    have : 2 < (N : ℝ) := by
      have : 0 < 32 * C' / ε ^ 3 + 2 / ε := by positivity
      linarith
    have : 2 < N := by exact_mod_cast this
    omega
  have hp2 : 2 < (p : ℝ) := by
    have : 0 < 32 * C' / ε ^ 3 + 2 / ε := by positivity
    linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hPpos : (0 : ℝ) < p := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcard_pos : (0 : ℝ) < ((cyclotomicBox p N).card : ℝ) ^ 2 := by
    rw [card_cyclotomicBox_eq]; push_cast; positivity
  set r : ℝ := √((p : ℝ) / ((p : ℝ) - 1))
  have hr_ge1 : 1 ≤ r := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by rw [one_le_div hp1_pos]; linarith)
  have hr_le2 : r ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ hp1_pos]; linarith)
  have hr_sub : r - 1 ≤ 1 / (2 * ((p : ℝ) - 1)) := by
    have hsq : r ^ 2 = (p : ℝ) / ((p : ℝ) - 1) := Real.sq_sqrt (by positivity)
    have hmul : (r - 1) * (r + 1) = 1 / ((p : ℝ) - 1) := by
      have : (r - 1) * (r + 1) = r ^ 2 - 1 := by ring
      rw [this, hsq]
      field_simp [hp1_pos.ne']
      ring
    have h2 : 2 ≤ r + 1 := by linarith
    have hle : (r - 1) * 2 ≤ (r - 1) * (r + 1) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    rw [hmul] at hle
    rw [le_div_iff₀ (by positivity)]
    have hle' := mul_le_mul_of_nonneg_right hle hp1_pos.le
    rw [div_mul_cancel₀ _ hp1_pos.ne'] at hle'
    linarith
  have hshift : 1 / √6 * (r - 1) ≤ ε / 2 := by
    have h6ge1 : (1 : ℝ) ≤ √6 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h16 : 1 / √6 ≤ 1 := div_le_one_of_le₀ h6ge1 (by positivity)
    have hpm1 : 1 / ε < (p : ℝ) - 1 := by
      have : 0 < 32 * C' / ε ^ 3 := by positivity
      have h2e : 2 / ε + 2 < (p : ℝ) := by linarith
      have : 1 / ε < 2 / ε := by
        rw [div_lt_div_iff_of_pos_right hε]; norm_num
      linarith
    calc
      1 / √6 * (r - 1) ≤ 1 * (1 / (2 * ((p : ℝ) - 1))) :=
        mul_le_mul h16 hr_sub (by linarith) (by positivity)
      _ = 1 / (2 * ((p : ℝ) - 1)) := one_mul _
      _ ≤ ε / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 1 < ε * ((p : ℝ) - 1) := by
          rwa [div_lt_iff₀ hε, mul_comm] at hpm1
        linarith
  -- Any pair with `> ε` deviation wrt `√(p - 1)` has `> ε / 4` deviation wrt `√p`.
  have hsub :
      ((cyclotomicBox p N ×ˢ cyclotomicBox p N).filter fun ab =>
          ε < |cyclotomicTraceDist p (cyclotomicLatticePoint K ab.1)
              (cyclotomicLatticePoint K ab.2) /
            (2 * N * p * √(p - 1 : ℝ)) - 1 / √6|) ⊆
      ((cyclotomicBox p N ×ˢ cyclotomicBox p N).filter fun ab =>
          ε / 4 < |cyclotomicTraceDist p (cyclotomicLatticePoint K ab.1)
              (cyclotomicLatticePoint K ab.2) /
            (2 * N * (p * √(p : ℝ))) - 1 / √6|) := by
    intro ab hab
    obtain ⟨hmem, hgt⟩ := Finset.mem_filter.mp hab
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    set X : ℝ := cyclotomicTraceDist p (cyclotomicLatticePoint K ab.1)
      (cyclotomicLatticePoint K ab.2)
    have hrel : X / (2 * N * p * √(p - 1 : ℝ)) =
        r * (X / (2 * N * (p * √(p : ℝ)))) := by
      have hr_eq : r = √(p : ℝ) / √((p : ℝ) - 1) := Real.sqrt_div hPpos.le _
      rw [hr_eq]
      have hsP : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hPpos).ne'
      have hsPm1 : √((p : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hp1_pos).ne'
      field_simp [hNpos.ne', hPpos.ne', hsP, hsPm1]
    have htri :
        |X / (2 * N * p * √(p - 1 : ℝ)) - 1 / √6| ≤
          r * |X / (2 * N * (p * √(p : ℝ))) - 1 / √6| + 1 / √6 * (r - 1) := by
      rw [hrel]
      have hsplit : r * (X / (2 * N * (p * √(p : ℝ)))) - 1 / √6 =
          r * (X / (2 * N * (p * √(p : ℝ))) - 1 / √6) + 1 / √6 * (r - 1) := by ring
      rw [hsplit]
      calc
        |r * (X / (2 * N * (p * √(p : ℝ))) - 1 / √6) + 1 / √6 * (r - 1)| ≤
            |r * (X / (2 * N * (p * √(p : ℝ))) - 1 / √6)| + |1 / √6 * (r - 1)| :=
          abs_add_le _ _
        _ = r * |X / (2 * N * (p * √(p : ℝ))) - 1 / √6| + 1 / √6 * (r - 1) := by
          rw [abs_mul, abs_of_nonneg (by linarith),
            abs_of_nonneg (show 0 ≤ 1 / √6 * (r - 1) by
              exact mul_nonneg (by positivity) (by linarith))]
    have h2 : r * |X / (2 * N * (p * √(p : ℝ))) - 1 / √6| ≤
        2 * |X / (2 * N * (p * √(p : ℝ))) - 1 / √6| :=
      mul_le_mul_of_nonneg_right hr_le2 (abs_nonneg _)
    linarith
  have hdev := hC (ε / 4) (by positivity) p N hne K hp hN1
  have hcard_le :
      ((((cyclotomicBox p N ×ˢ cyclotomicBox p N).filter fun ab =>
          ε < |cyclotomicTraceDist p (cyclotomicLatticePoint K ab.1)
              (cyclotomicLatticePoint K ab.2) /
            (2 * N * p * √(p - 1 : ℝ)) - 1 / √6|).card : ℝ)) /
        ((cyclotomicBox p N).card : ℝ) ^ 2 ≤ C / (ε / 4) ^ 2 * (1 / p + 1 / N) :=
    (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hcard_pos.le).trans
      hdev
  have hbound : C / (ε / 4) ^ 2 * (1 / p + 1 / N) < ε := by
    have hC_le : C ≤ C' := by simp only [C']; linarith [le_max_left C 0]
    have h1 : C / (ε / 4) ^ 2 * (1 / p + 1 / N) ≤ 16 * C' / ε ^ 2 * (1 / p + 1 / N) := by
      have : C / (ε / 4) ^ 2 = 16 * C / ε ^ 2 := by field_simp [hε.ne']; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    have hp_big : 32 * C' / ε ^ 3 < (p : ℝ) := by
      have : 0 < 2 / ε + 2 := by positivity
      linarith
    have hN_big : 32 * C' / ε ^ 3 < (N : ℝ) := by
      have : 0 < 2 / ε + 2 := by positivity
      linarith
    have h1p : 1 / (p : ℝ) < ε ^ 3 / (32 * C') := by
      rw [div_lt_div_iff₀ hPpos (by positivity)]
      have hmul := (div_lt_iff₀ (show (0 : ℝ) < ε ^ 3 by positivity)).mp hp_big
      linarith
    have h1N : 1 / (N : ℝ) < ε ^ 3 / (32 * C') := by
      rw [div_lt_div_iff₀ hNpos (by positivity)]
      have hmul := (div_lt_iff₀ (show (0 : ℝ) < ε ^ 3 by positivity)).mp hN_big
      linarith
    have hsum : 1 / (p : ℝ) + 1 / (N : ℝ) < ε ^ 3 / (16 * C') := by
      have hhalf : ε ^ 3 / (32 * C') + ε ^ 3 / (32 * C') = ε ^ 3 / (16 * C') := by
        field_simp [hC'pos.ne']
        ring
      linarith
    have h2 : 16 * C' / ε ^ 2 * (1 / (p : ℝ) + 1 / (N : ℝ)) <
        16 * C' / ε ^ 2 * (ε ^ 3 / (16 * C')) :=
      mul_lt_mul_of_pos_left hsum (by positivity)
    have h3 : 16 * C' / ε ^ 2 * (ε ^ 3 / (16 * C')) = ε := by
      field_simp [hC'pos.ne', hε.ne']
    linarith
  have hlt := lt_of_le_of_lt hcard_le hbound
  exact (div_lt_iff₀ hcard_pos).mp hlt

end

end MetaMathlibExt
