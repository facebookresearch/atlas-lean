/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitions
import Mathlib
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitionPrimePower
import MathlibExt.Combinatorics.Enumerative.Partition.GaussThetaEulerProduct

/-!
# Congruences modulo 24 for triples of 2-regular partitions

For positive `t` coprime to six and `N = 33` or `N = 57`, the number of triples of
2-regular partitions of `9 * n + (N * t ^ 2 - 1) / 8` is divisible by twenty-four.
The proof combines the prime-power congruence modulo three with a generating-series
reduction modulo eight. An involution pairs the theta-series terms at indices four
and seven modulo nine.

## References

* Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
  and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Theorem 1,
  Equation (4).
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

private theorem norm_residues (n : ℕ) (x y : ℤ)
    (he : x ^ 2 + 8 * y ^ 2 = 8 * (n : ℤ) + 1) (hn : n % 9 = 4 ∨ n % 9 = 7) :
    x % 3 ≠ 0 ∧ y % 3 ≠ 0 ∧ ((x - y) % 3 = 0 ∨ (x + y) % 3 = 0) ∧ x % 2 = 1 := by
  have hxlo : 0 ≤ x % 3 := by omega
  have hxhi : x % 3 < 3 := by omega
  have hylo : 0 ≤ y % 3 := by omega
  have hyhi : y % 3 < 3 := by omega
  have hxtlo : 0 ≤ x % 2 := by omega
  have hxthi : x % 2 < 2 := by omega
  have hm3 : (x ^ 2 + 8 * y ^ 2) % 3 = 0 := by rw [he]; omega
  have hm9 : (x ^ 2 + 8 * y ^ 2) % 9 = 3 ∨ (x ^ 2 + 8 * y ^ 2) % 9 = 6 := by
    rw [he]; omega
  have hx3 : x % 3 ≠ 0 := by
    intro hx
    have hy : y % 3 = 0 := by
      simp only [pow_two, Int.add_emod, Int.mul_emod, Int.emod_emod, hx] at hm3
      interval_cases h : y % 3 <;> norm_num [h] at hm3
      rfl
    have hx9 : x ^ 2 % 9 = 0 := by
      apply Int.emod_eq_zero_of_dvd
      exact pow_dvd_pow_of_dvd (Int.dvd_of_emod_eq_zero hx) 2
    have hy9 : y ^ 2 % 9 = 0 := by
      apply Int.emod_eq_zero_of_dvd
      exact pow_dvd_pow_of_dvd (Int.dvd_of_emod_eq_zero hy) 2
    simp [Int.add_emod, Int.mul_emod, hx9, hy9] at hm9
  have hy3 : y % 3 ≠ 0 := by
    intro hy
    simp only [pow_two, Int.add_emod, Int.mul_emod, Int.emod_emod, hy] at hm3
    interval_cases h : x % 3 <;> norm_num [h] at hm3; omega
  have hr : (x - y) % 3 = 0 ∨ (x + y) % 3 = 0 := by
    have hx : x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hy : y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega
  refine ⟨hx3, hy3, hr, ?_⟩
  have hx2 : x ^ 2 % 2 = 1 := by omega
  rw [pow_two, Int.mul_emod] at hx2
  interval_cases h : x % 2 <;> norm_num [h] at hx2
  rfl

private def normPairMap (a : ℤ × ℤ) : ℤ × ℤ :=
  if (a.1 - a.2) % 3 = 0 then
    (|(a.1 + 8 * a.2) / 3|, |(a.1 - a.2) / 3|)
  else
    (|(a.1 - 8 * a.2) / 3|, |(-a.1 - a.2) / 3|)

private theorem normPairMap_norm (n : ℕ) (x y : ℤ)
    (he : x ^ 2 + 8 * y ^ 2 = 8 * (n : ℤ) + 1) (hn : n % 9 = 4 ∨ n % 9 = 7) :
    (normPairMap (x,y)).1 ^ 2 + 8 * (normPairMap (x,y)).2 ^ 2 = 8 * (n : ℤ) + 1 := by
  have hr := norm_residues n x y he hn
  unfold normPairMap
  split_ifs with h
  · have hu : 3 * ((x + 8 * y) / 3) = x + 8 * y := by omega
    have hv : 3 * ((x - y) / 3) = x - y := by omega
    simp only [sq_abs]
    have hu2 := congrArg (fun z : ℤ => z ^ 2) hu
    have hv2 := congrArg (fun z : ℤ => z ^ 2) hv
    nlinarith only [hu2, hv2, he]
  · have h' : (x + y) % 3 = 0 := hr.2.2.1.resolve_left h
    have hu : 3 * ((x - 8 * y) / 3) = x - 8 * y := by omega
    have hv : 3 * ((-x - y) / 3) = -x - y := by omega
    simp only [sq_abs]
    have hu2 := congrArg (fun z : ℤ => z ^ 2) hu
    have hv2 := congrArg (fun z : ℤ => z ^ 2) hv
    nlinarith only [hu2, hv2, he]

private theorem normPairMap_involutive (n : ℕ) (x y : ℤ) (hx : 0 < x) (hy : 0 < y)
    (he : x ^ 2 + 8 * y ^ 2 = 8 * (n : ℤ) + 1) (hn : n % 9 = 4 ∨ n % 9 = 7) :
    normPairMap (normPairMap (x,y)) = (x,y) := by
  have hr := norm_residues n x y he hn
  have hnew := normPairMap_norm n x y he hn
  have hnres := norm_residues n _ _ hnew hn
  by_cases h : (x - y) % 3 = 0
  · let u := (x + 8 * y) / 3
    let v := (x - y) / 3
    have hu : 3 * u = x + 8 * y := by dsimp [u]; omega
    have hv : 3 * v = x - y := by dsimp [v]; omega
    have hup : 0 ≤ u := by omega
    have huv : (u - v) % 3 = 0 := by omega
    have hm : normPairMap (x,y) = (|u|, |v|) := by simp [normPairMap, h, u, v]
    rw [hm, normPairMap]
    change (if (|u| - |v|) % 3 = 0 then _ else _) = _
    rw [abs_of_nonneg hup]
    by_cases hvp : 0 ≤ v
    · rw [abs_of_nonneg hvp, ite_eq_left huv]
      have he1 : (u + 8 * v) / 3 = x := by omega
      have he2 : (u - v) / 3 = y := by omega
      simp [he1, he2, abs_of_pos hx, abs_of_pos hy]
    · have huv' : (u + v) % 3 ≠ 0 := by
        have hnres' : |u| % 3 ≠ 0 := by simpa only [hm] using hnres.1
        rw [abs_of_nonneg hup] at hnres'
        omega
      rw [abs_of_neg (by omega : v < 0), sub_neg_eq_add, ite_eq_right huv']
      have he1 : (u - 8 * -v) / 3 = x := by omega
      have he2 : (-u - -v) / 3 = -y := by omega
      simp only [mul_neg, sub_neg_eq_add] at he1 he2
      simp [he1, he2, abs_of_pos hx, abs_of_pos hy]
  · have h' : (x + y) % 3 = 0 := hr.2.2.1.resolve_left h
    let u := (x - 8 * y) / 3
    let v := (-x - y) / 3
    have hu : 3 * u = x - 8 * y := by dsimp [u]; omega
    have hv : 3 * v = -x - y := by dsimp [v]; omega
    have hvn : v < 0 := by omega
    have huv : (u + v) % 3 = 0 := by omega
    have hm : normPairMap (x,y) = (|u|, |v|) := by simp [normPairMap, h, u, v]
    rw [hm, normPairMap]
    change (if (|u| - |v|) % 3 = 0 then _ else _) = _
    rw [abs_of_neg hvn, sub_neg_eq_add]
    by_cases hup : 0 ≤ u
    · rw [abs_of_nonneg hup, ite_eq_left huv]
      have he1 : (u + 8 * -v) / 3 = x := by omega
      have he2 : (u - -v) / 3 = -y := by omega
      simp only [mul_neg, sub_neg_eq_add] at he1 he2
      simp [he1, he2, abs_of_pos hx, abs_of_pos hy]
    · have huv' : (-u + v) % 3 ≠ 0 := by
        have hnres' : |u| % 3 ≠ 0 := by simpa only [hm] using hnres.1
        rw [abs_of_neg (by omega : u < 0)] at hnres'
        omega
      rw [abs_of_neg (by omega : u < 0), ite_eq_right huv']
      have he1 : (-u - 8 * -v) / 3 = -x := by omega
      have he2 : (- -u - -v) / 3 = -y := by omega
      simp only [mul_neg, sub_neg_eq_add, neg_neg] at he1 he2
      simp [he1, he2, abs_of_pos hx, abs_of_pos hy]

private def normPairs (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc 1 (8 * (n : ℤ) + 1)) ×ˢ (Finset.Icc 1 (8 * (n : ℤ) + 1))).filter
    fun a => a.1 ^ 2 + 8 * a.2 ^ 2 = 8 * (n : ℤ) + 1

private theorem mem_normPairs (n : ℕ) (a : ℤ × ℤ) :
    a ∈ normPairs n ↔ 0 < a.1 ∧ 0 < a.2 ∧ a.1 ^ 2 + 8 * a.2 ^ 2 = 8 * (n : ℤ) + 1 := by
  rcases a with ⟨x, y⟩
  simp only [normPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx, _⟩, ⟨hy, _⟩⟩, he⟩
    exact ⟨by omega, by omega, he⟩
  · rintro ⟨hx, hy, he⟩
    refine ⟨⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩, he⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y]

private theorem normPairMap_mem (n : ℕ) (a : ℤ × ℤ) (ha : a ∈ normPairs n)
    (hn : n % 9 = 4 ∨ n % 9 = 7) : normPairMap a ∈ normPairs n := by
  obtain ⟨hx, hy, he⟩ := (mem_normPairs n a).mp ha
  have hnew := normPairMap_norm n a.1 a.2 he hn
  simp only [Prod.mk.eta] at hnew
  have hr := norm_residues n _ _ hnew hn
  have hxp : 0 ≤ (normPairMap a).1 := by unfold normPairMap; split_ifs <;> exact abs_nonneg _
  have hyp : 0 ≤ (normPairMap a).2 := by unfold normPairMap; split_ifs <;> exact abs_nonneg _
  exact (mem_normPairs n _).mpr ⟨by omega, by omega, hnew⟩

private theorem normPairMap_parity (n : ℕ) (x y : ℤ)
    (he : x ^ 2 + 8 * y ^ 2 = 8 * (n : ℤ) + 1) (hn : n % 9 = 4 ∨ n % 9 = 7) :
    ((normPairMap (x,y)).2 + y) % 2 = 1 := by
  obtain ⟨_, _, hr, hx2⟩ := norm_residues n x y he hn
  unfold normPairMap
  split_ifs with h
  · have hv : 3 * ((x - y) / 3) = x - y := by omega
    change (|(x - y) / 3| + y) % 2 = 1
    by_cases hp : 0 ≤ (x - y) / 3
    · rw [abs_of_nonneg hp]; omega
    · rw [abs_of_neg (by omega : (x - y) / 3 < 0)]; omega
  · have h' : (x + y) % 3 = 0 := hr.resolve_left h
    have hv : 3 * ((-x - y) / 3) = -x - y := by omega
    change (|(-x - y) / 3| + y) % 2 = 1
    by_cases hp : 0 ≤ (-x - y) / 3
    · rw [abs_of_nonneg hp]; omega
    · rw [abs_of_neg (by omega : (-x - y) / 3 < 0)]; omega

private theorem normPairs_sum (n : ℕ) (hn : n % 9 = 4 ∨ n % 9 = 7) :
    ∑ a ∈ normPairs n, (-1 : ZMod 4) ^ a.2.toNat = 0 := by
  apply Finset.sum_involution (fun a _ => normPairMap a)
  · intro a ha
    obtain ⟨hx, hy, he⟩ := (mem_normPairs n a).mp ha
    obtain ⟨_, hy', _⟩ := (mem_normPairs n _).mp (normPairMap_mem n a ha hn)
    have hpar := normPairMap_parity n a.1 a.2 he hn
    simp only [Prod.mk.eta] at hpar
    have hnat : (a.2.toNat : ℤ) = a.2 := Int.toNat_of_nonneg (le_of_lt hy)
    have hnat' : ((normPairMap a).2.toNat : ℤ) = (normPairMap a).2 :=
      Int.toNat_of_nonneg (le_of_lt hy')
    have hpn : (a.2.toNat + (normPairMap a).2.toNat) % 2 = 1 := by omega
    simp only [neg_one_pow_eq_ite, Nat.even_iff]
    split_ifs <;> norm_num <;> omega
  · intro a ha _ hfix
    have he := ((mem_normPairs n a).mp ha).2.2
    have hpar := normPairMap_parity n a.1 a.2 he hn
    simp only [Prod.mk.eta] at hpar
    rw [hfix] at hpar
    omega
  · intro a ha
    exact normPairMap_mem n a ha hn
  · intro a ha
    obtain ⟨hx, hy, he⟩ := (mem_normPairs n a).mp ha
    exact normPairMap_involutive n a.1 a.2 hx hy he hn

private theorem triangle_norm (k : ℕ) :
    (2 * (k : ℤ) + 1) ^ 2 = 8 * ((k + 1).choose 2 : ℤ) + 1 := by
  have he : 2 * ((k + 1).choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast two_mul_choose_two_succ k
  nlinarith only [he]

private theorem triangle_bound (k : ℕ) : k ≤ (k + 1).choose 2 := by
  have he := triangle_norm k
  have hk : (k : ℤ) ≤ (k : ℤ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) k
  have hle : (k : ℤ) ≤ ((k + 1).choose 2 : ℤ) := by nlinarith only [he, hk]
  exact_mod_cast hle

private theorem jacobi_weight_mod_four (k : ℕ) :
    (-1 : ZMod 4) ^ k * (2 * (k : ZMod 4) + 1) = 1 := by
  simp only [neg_one_pow_eq_ite, Nat.even_iff]
  have hcast : (k : ZMod 4) = (k % 4 : ℕ) := (ZMod.natCast_mod k 4).symm
  rw [hcast]
  have hb : k % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : k % 4
  · simp [show k % 2 = 0 by omega]
  · norm_num [show k % 2 = 1 by omega]
    decide
  · norm_num [show k % 2 = 0 by omega]
    decide
  · norm_num [show k % 2 = 1 by omega]
    decide

private theorem coeff_jacobi_truncated (n d : ℕ) (hd : d ≤ n) :
    coeff d jacobiCubeSeries = ∑ k ∈ Finset.range (n + 1),
      if (k + 1).choose 2 = d then (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) else 0 := by
  rw [jacobiCubeSeries, coeff_mk]
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hd 1))
  intro k _ hk
  have hb := triangle_bound k
  exact ite_eq_right (by simp only [Finset.mem_range] at hk; omega)

private theorem coeff_square_truncated (n d : ℕ) (hd : d ≤ n) :
    coeff d (positiveUnilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m)) =
      ∑ m ∈ Finset.Icc 1 n, if m ^ 2 = d then (-1 : ℤ) ^ m else 0 := by
  rw [coeff_positiveUnilateralSeries]
  apply Finset.sum_subset (Finset.Icc_subset_Icc (le_refl 1) hd)
  intro m hm hnot
  have hb := Nat.le_self_pow (by decide : 2 ≠ 0) m
  simp only [Finset.mem_Icc] at hm hnot
  exact ite_eq_right (by omega)

private theorem coeff_jacobi_square (n : ℕ) :
    coeff n (jacobiCubeSeries * positiveUnilateralSeries (fun m => m ^ 2)
      (fun m => (-1 : ℤ) ^ m)) =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.Icc 1 n,
        if (k + 1).choose 2 + m ^ 2 = n then
          ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * (-1 : ℤ) ^ m else 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have ht (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      coeff i jacobiCubeSeries * coeff (n - i)
        (positiveUnilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m)) =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.Icc 1 n,
        (if (k + 1).choose 2 = i then (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) else 0) *
          (if m ^ 2 = n - i then (-1 : ℤ) ^ m else 0) := by
    rw [coeff_jacobi_truncated n i (by simp only [Finset.mem_range] at hi; omega),
      coeff_square_truncated n (n - i) (Nat.sub_le n i), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl ht, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hk : (k + 1).choose 2 ≤ n
  · rw [Finset.sum_eq_single ((k + 1).choose 2)]
    · simp only [ite_true]
      have he : m ^ 2 = n - (k + 1).choose 2 ↔ (k + 1).choose 2 + m ^ 2 = n := by omega
      simp only [he]
      split_ifs <;> simp
    · intro i _ hi
      simp [hi.symm]
    · simp only [Finset.mem_range]
      omega
  · have hzero : ∀ i ∈ Finset.range (n + 1), (k + 1).choose 2 ≠ i := by
      intro i hi
      simp only [Finset.mem_range] at hi
      omega
    rw [ite_eq_right (show (k + 1).choose 2 + m ^ 2 ≠ n by omega)]
    apply Finset.sum_eq_zero
    intro i hi
    rw [ite_eq_right (hzero i hi), zero_mul]

private theorem triple_series_mod_eight :
    lRegularPartitionSeries (ZMod 8) 2 ^ 3 =
      map (Int.castRingHom (ZMod 8))
        (jacobiCubeSeries * (1 + 2 * positiveUnilateralSeries (fun m => m ^ 2)
          (fun m => (-1 : ℤ) ^ m))) := by
  let φ := map (Int.castRingHom (ZMod 8))
  have hcont : Continuous φ := continuous_pi fun d =>
    (continuous_of_discreteTopology (f := fun z : ℤ => (z : ZMod 8))).comp (continuous_apply d)
  have hparts : HasProd (fun i : ℕ => (1 : (ZMod 8)⟦X⟧) + X ^ (i + 1))
      (lRegularPartitionSeries (ZMod 8) 2) := by
    have heq : (mk fun n => ((Nat.Partition.restricted n (¬ 2 ∣ ·)).card : ZMod 8)) =
        lRegularPartitionSeries (ZMod 8) 2 := by
      ext n
      rw [coeff_mk, coeff_lRegularPartitionSeries]
      rfl
    rw [← heq]
    simpa only [Nat.Partition.card_restricted_eq_card_countRestricted _ (by decide : 0 < 2),
      Finset.sum_range_succ, Finset.sum_range_zero, mul_zero, mul_one, pow_zero, pow_one,
      zero_add] using Nat.Partition.hasProd_powerSeriesMk_card_countRestricted (ZMod 8)
        (m := 2) (by decide)
  have hone : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (i + 1)) (qEulerProduct 1) := by
    simpa only [qEulerProduct_one] using WithPiTopology.hasProd_one_sub_X_pow ℤ
  have hmul : Multipliable (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (2 * (i + 1))) := by
    simp_rw [sub_eq_add_neg]
    apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    simp only [order_neg, order_X_pow]
    exact ENat.tendsto_natCast_nhds_top.comp (Filter.tendsto_atTop_mono
      (fun i : ℕ => by omega : ∀ i : ℕ, i + 1 ≤ 2 * (i + 1))
      (Filter.tendsto_add_atTop_nat 1))
  have htwo : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (2 * (i + 1)))
      (qEulerProduct 2) := hmul.hasProd
  have hX : φ (X : ℤ⟦X⟧) = X := by simp [φ]
  have htwomap := htwo.map φ hcont
  simp only [Function.comp_def, map_sub, map_one, map_pow, hX] at htwomap
  have hfivemap := (hone.pow 5).map φ hcont
  simp only [Function.comp_def, map_sub, map_one, map_pow, hX] at hfivemap
  have hprod : lRegularPartitionSeries (ZMod 8) 2 ^ 3 * φ (qEulerProduct 2) =
      φ (qEulerProduct 1) ^ 5 := by
    apply HasProd.unique _ hfivemap
    apply ((hparts.pow 3).mul htwomap).congr_fun
    intro i
    rw [mul_comm 2 (i + 1), pow_mul]
    have h8 : (8 : (ZMod 8)⟦X⟧) = 0 := by
      change C (8 : ZMod 8) = 0
      simp only [show (8 : ZMod 8) = 0 by decide, map_zero]
    linear_combination (-X ^ (i + 1) + (X ^ (i + 1)) ^ 2 - (X ^ (i + 1)) ^ 3 +
      (X ^ (i + 1)) ^ 4) * h8
  have hunit : IsUnit (φ (qEulerProduct 2)) := by
    apply IsUnit.map φ
    rw [isUnit_iff_constantCoeff, constantCoeff_qEulerProduct (by decide : 1 ≤ 2)]
    exact isUnit_one
  have hj : φ (qEulerProduct 1) ^ 3 = φ jacobiCubeSeries := by
    rw [← map_pow, qEulerProduct_one, pentagonalSeries_pow_three]
  have hθ := qEulerProduct_square_theta_identity
  have hθ' := hθ.1
  rw [hθ.2] at hθ'
  have hθmap := congrArg φ hθ'
  simp only [map_pow, map_mul] at hθmap
  change lRegularPartitionSeries (ZMod 8) 2 ^ 3 = _
  rw [map_mul]
  apply hunit.mul_right_cancel
  calc
    _ = φ (qEulerProduct 1) ^ 5 := hprod
    _ = φ (qEulerProduct 1) ^ 3 *
        (φ (qEulerProduct 2) * φ (1 + 2 * positiveUnilateralSeries (fun m => m ^ 2)
          (fun m => (-1 : ℤ) ^ m))) := by rw [← hθmap]; ring
    _ = _ := by rw [hj]; ring

private theorem jacobi_square_coeff_mod_four (n : ℕ) (hn : n % 9 = 4 ∨ n % 9 = 7) :
    (coeff (R := ℤ) n (jacobiCubeSeries * positiveUnilateralSeries (fun m => m ^ 2)
      (fun m => (-1 : ℤ) ^ m)) : ZMod 4) = 0 := by
  rw [coeff_jacobi_square]
  have hw (k m : ℕ) : ((((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * (-1 : ℤ) ^ m : ℤ) :
      ZMod 4) = (-1 : ZMod 4) ^ m := by
    push_cast
    rw [jacobi_weight_mod_four, one_mul]
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_zero, hw]
  rw [← Finset.sum_product (Finset.range (n + 1)) (Finset.Icc 1 n)
    (fun a : ℕ × ℕ => if (a.1 + 1).choose 2 + a.2 ^ 2 = n then
      (-1 : ZMod 4) ^ a.2 else 0), ← Finset.sum_filter]
  let s := ((Finset.range (n + 1)) ×ˢ (Finset.Icc 1 n)).filter
    fun a => (a.1 + 1).choose 2 + a.2 ^ 2 = n
  change (∑ a ∈ s, (-1 : ZMod 4) ^ a.2) = 0
  have hs : (∑ a ∈ s, (-1 : ZMod 4) ^ a.2) =
      ∑ a ∈ normPairs n, (-1 : ZMod 4) ^ a.2.toNat := by
    apply Finset.sum_bij (fun a _ => (((2 * a.1 + 1 : ℕ) : ℤ), (a.2 : ℤ)))
    · intro a ha
      simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at ha
      apply (mem_normPairs n _).mpr
      have hy : (0 : ℤ) < (a.2 : ℤ) := by exact_mod_cast (by omega : 0 < a.2)
      refine ⟨by positivity, hy, ?_⟩
      have ht := triangle_norm a.1
      have he : ((a.1 + 1).choose 2 : ℤ) + (a.2 : ℤ) ^ 2 = (n : ℤ) := by
        exact_mod_cast ha.2
      push_cast
      nlinarith only [ht, he]
    · intro a ha b hb h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      push_cast at h₁ h₂
      exact Prod.ext (by omega) (by omega)
    · intro a ha
      obtain ⟨hx, hy, he⟩ := (mem_normPairs n a).mp ha
      have hr := norm_residues n a.1 a.2 he hn
      let k := (a.1.toNat - 1) / 2
      let m := a.2.toNat
      have hxN : ((2 * k + 1 : ℕ) : ℤ) = a.1 := by dsimp [k]; omega
      have hmN : (m : ℤ) = a.2 := by dsimp [m]; omega
      have htri : (k + 1).choose 2 + m ^ 2 = n := by
        have ht := triangle_norm k
        push_cast at hxN
        rw [← hxN, ← hmN] at he
        have h' : ((k + 1).choose 2 : ℤ) + (m : ℤ) ^ 2 = (n : ℤ) := by
          nlinarith only [ht, he]
        exact_mod_cast h'
      have hk : k ≤ n := (triangle_bound k).trans (by omega)
      have hm : m ≤ n := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m]
      have hmem : (k,m) ∈ s := by
        simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        exact ⟨⟨by omega, ⟨by dsimp [m]; omega, hm⟩⟩, htri⟩
      exact ⟨(k,m), hmem, Prod.ext hxN hmN⟩
    · intro a _
      simp
  exact hs.trans (normPairs_sum n hn)

private theorem triple_mod_eight (n : ℕ) (hn : n % 9 = 4 ∨ n % 9 = 7) :
    Nat.ModEq 8 (tripleRegularPartitionCount 2 n) 0 := by
  let S := positiveUnilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m)
  have hJ : coeff n jacobiCubeSeries = 0 := by
    apply coeff_jacobiCubeSeries_eq_zero
    intro k hk
    have ht := triangle_norm k
    rw [hk] at ht
    have hr := norm_residues n (2 * (k : ℤ) + 1) 0 (by simpa using ht) hn
    exact hr.2.1 rfl
  have hfour : (4 : ℤ) ∣ coeff n (jacobiCubeSeries * S) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (jacobi_square_coeff_mod_four n hn)
  have height : (8 : ℤ) ∣ 2 * coeff n (jacobiCubeSeries * S) := by
    obtain ⟨a, ha⟩ := hfour
    exact ⟨a, by rw [ha]; ring⟩
  have hcoef : coeff n (jacobiCubeSeries * (1 + 2 * S)) =
      2 * coeff n (jacobiCubeSeries * S) := by
    rw [show jacobiCubeSeries * (1 + 2 * S) =
      jacobiCubeSeries + 2 * (jacobiCubeSeries * S) by ring, map_add, coeff_ofNat_mul, hJ,
      zero_add]
  have h := congrArg (coeff n) triple_series_mod_eight
  rw [coeff_lRegularPartitionSeries_pow, coeff_map] at h
  change (tripleRegularPartitionCount 2 n : ZMod 8) =
    (coeff (R := ℤ) n (jacobiCubeSeries * (1 + 2 * S)) : ZMod 8) at h
  rw [hcoef] at h
  have hz : (tripleRegularPartitionCount 2 n : ZMod 8) = 0 :=
    h.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr height)
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hz)

private theorem index_residue (t n N : ℕ) (ht : 0 < t) (hcoprime : Nat.gcd t 6 = 1)
    (hN : N = 33 ∨ N = 57) :
    (9 * n + (N * t ^ 2 - 1) / 8) % 9 = 4 ∨ (9 * n + (N * t ^ 2 - 1) / 8) % 9 = 7 := by
  have ht₂ : t % 2 = 1 := by
    by_contra h
    have hg : 2 ∣ Nat.gcd t 6 := Nat.dvd_gcd (by omega) (by decide)
    omega
  have ht₃ : t % 3 ≠ 0 := by
    intro h
    have hg : 3 ∣ Nat.gcd t 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)
    omega
  have htSq₈ : t ^ 2 % 8 = 1 := by
    have hr : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases hr with h | h | h | h <;> simp [h]
  have htSq₃ : t ^ 2 % 3 = 1 := by
    have hr : t % 3 = 1 ∨ t % 3 = 2 := by omega
    rw [Nat.pow_mod]
    rcases hr with h | h <;> simp [h]
  have htSq : 1 ≤ t ^ 2 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) t]
  rcases hN with rfl | rfl
  · have hd : 8 ∣ 33 * t ^ 2 - 1 := by omega
    have hq := Nat.mul_div_cancel' hd
    left
    omega
  · have hd : 8 ∣ 57 * t ^ 2 - 1 := by omega
    have hq := Nat.mul_div_cancel' hd
    right
    omega

/--
**Congruences modulo 24 for triples of 2-regular partitions.** Let $T_2(n)$ be the number of
triples of 2-regular partitions (partitions with no even part) whose sizes add up to $n$. For
natural numbers $t, n$ with $\gcd(t, 6) = 1$ and $N \in \{33, 57\}$,
$$T_2\left(9n + \frac{N t^2 - 1}{8}\right) \equiv 0 \pmod{24}.$$
The coprimality condition implies $t > 0$, as required in the cited statement.
Here $N t^2 - 1$ is divisible by $8$, so the fraction is an integer.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Theorem 1, equation
T29n24.
-/
public theorem tripleTwo_mod_twentyFour (t n N : ℕ)
    (hcoprime : Nat.gcd t 6 = 1) (hN : N = 33 ∨ N = 57) :
    Nat.ModEq 24 (tripleRegularPartitionCount 2 (9 * n + (N * t ^ 2 - 1) / 8)) 0 := by
  have ht : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro h
    subst t
    exact (by decide : Nat.gcd 0 6 ≠ 1) hcoprime
  let k := 9 * n + (N * t ^ 2 - 1) / 8
  have hk : k % 9 = 4 ∨ k % 9 = 7 := index_residue t n N ht hcoprime hN
  have h₈ : Nat.ModEq 8 (tripleRegularPartitionCount 2 k) 0 := triple_mod_eight k hk
  have h₃ : Nat.ModEq 3 (tripleRegularPartitionCount 2 k) 0 := by
    have hk₃ : 3 * (k / 3) + 1 = k := by omega
    rw [tripleRegularPartitionCount, ← hk₃]
    simpa using kTupleRegularPartition_primePower_congruent 3 1 2 1 1 1 (k / 3)
      Nat.prime_three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 3)).mp ⟨h₈, h₃⟩

end

end MetaMathlibExt
