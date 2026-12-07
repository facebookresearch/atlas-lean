/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlined
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Congruences modulo six for three-regular cubic partitions with odd parts overlined

The coefficients of the regular cubic Euler quotient satisfy two congruences on prime-power
progressions. The base congruence follows from theta products and parity. Signed pentagonal
coefficients descend at primes with Legendre symbol `(-3/p) = -1` through the form `x² + 3y²`.

## References

* Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular Cubic
  Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101, Theorem 7, eq. (46)
  and the unnumbered congruence after it.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

private abbrev red (p : ℕ) := PowerSeries.map (Int.castRingHom (ZMod p))

private lemma euler_frobenius (p k : ℕ) [Fact p.Prime] (hk : 0 < k) :
    red p (𝔣 (k * p)) = red p (𝔣 k) ^ p := by
  ext n
  simp only [red, ← map_pow, coeff_map, Int.coe_castRingHom,
    ZMod.intCast_eq_intCast_iff]
  simpa using (qEulerProduct_iterated_primePower_congruence p 1 k 1 1
    Fact.out hk (by decide) (by decide) (by decide) n).symm

private lemma cubic_reduce_two :
    red 2 (regularCubicOverlinedSeries 3) * red 2 (𝔣 4) = red 2 (𝔣 12) := by
  have h := regularCubicOverlinedCount_generatingFunction (l := 3) (by decide)
  have hm : mk (regularCubicOverlinedCount 3) = regularCubicOverlinedSeries 3 := by
    ext n
    simp [regularCubicOverlinedCount]
  rw [hm] at h
  have hr := congrArg (red 2) h
  simp only [map_mul, map_pow] at hr
  have h12 : red 2 (𝔣 2) = red 2 (𝔣 1) ^ 2 := euler_frobenius 2 1 (by decide)
  have h36 : red 2 (𝔣 6) = red 2 (𝔣 3) ^ 2 := euler_frobenius 2 3 (by decide)
  rw [← h12, ← h36] at hr
  have hu : IsUnit (red 2 (𝔣 2) * red 2 (𝔣 6)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [red, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_map]
    simp [coeff_zero_eq_constantCoeff_apply,
      constantCoeff_qEulerProduct (by decide : 1 ≤ 2),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 6)]
  apply mul_left_cancel₀ hu.ne_zero
  linear_combination hr

private lemma cubic_odd_even (n : ℕ) :
    regularCubicOverlinedCount 3 (2 * n + 1) ≡ 0 [ZMOD 2] := by
  let F := 𝔣 3 * invOfUnit (𝔣 1) 1
  have hF : F * 𝔣 1 = 𝔣 3 := by
    dsimp [F]
    rw [mul_assoc, invOfUnit_mul _ _ (by simpa using constantCoeff_qEulerProduct (le_refl 1)),
      mul_one]
  have hE : red 2 (regularCubicOverlinedSeries 3) = expand 4 (by decide) (red 2 F) := by
    have hu : IsUnit (red 2 (𝔣 4)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp [red, coeff_map, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_qEulerProduct (by decide : 1 ≤ 4)]
    apply mul_right_cancel₀ hu.ne_zero
    rw [cubic_reduce_two]
    have he := congrArg (red 2) (congrArg (expand 4 (by decide)) hF)
    simpa only [map_mul, expand_qEulerProduct 4 1 (by decide) (by decide),
      expand_qEulerProduct 4 3 (by decide) (by decide), map_expand] using he.symm
  have hcoeff := congrArg (coeff (2 * n + 1)) hE
  rw [coeff_expand_of_not_dvd 4 (by decide) (red 2 F) (by omega)] at hcoeff
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcoeff |>.modEq_zero_int

private lemma cubic_reduce_three :
    red 3 (regularCubicOverlinedSeries 3) * red 3 (𝔣 2) ^ 2 =
      red 3 (𝔣 1) ^ 4 * red 3 (𝔣 4) ^ 2 := by
  have h := regularCubicOverlinedCount_generatingFunction (l := 3) (by decide)
  have hm : mk (regularCubicOverlinedCount 3) = regularCubicOverlinedSeries 3 := by
    ext n
    simp [regularCubicOverlinedCount]
  rw [hm] at h
  have hr := congrArg (red 3) h
  simp only [map_mul, map_pow] at hr
  have h13 : red 3 (𝔣 3) = red 3 (𝔣 1) ^ 3 := euler_frobenius 3 1 (by decide)
  have h26 : red 3 (𝔣 6) = red 3 (𝔣 2) ^ 3 := euler_frobenius 3 2 (by decide)
  have h412 : red 3 (𝔣 12) = red 3 (𝔣 4) ^ 3 := euler_frobenius 3 4 (by decide)
  rw [h13, h26, h412] at hr
  have hk (k : ℕ) (hk : 1 ≤ k) : IsUnit (red 3 (𝔣 k)) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct hk]
    exact isUnit_one
  have hu := ((hk 1 (by decide)).pow 2).mul (hk 4 (by decide)) |>.mul (hk 2 (by decide))
  apply mul_left_cancel₀ hu.ne_zero
  linear_combination hr

private lemma inert_coordinates (p : ℕ) [Fact p.Prime]
    (hleg : legendreSym p (-3) = -1) (x y : ℤ)
    (h : (p : ℤ) ∣ x ^ 2 + 3 * y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  exact legendreSym.prime_dvd_of_eq_neg_one hleg
    (by simpa only [neg_mul, sub_neg_eq_add] using h)


private lemma rescale_even_expansion (k : ℕ) (hk : k ≠ 0) (F : ℤ⟦X⟧) :
    rescale (-1 : ℤ) (expand (2 * k) (by positivity) F) =
      expand (2 * k) (by positivity) F := by
  ext n
  rw [coeff_rescale, coeff_expand]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    simp [pow_mul]
  · simp

private lemma twisted_euler_pair :
    rescale (-1 : ℤ) (𝔣 1) * 𝔣 1 * 𝔣 4 = 𝔣 2 ^ 3 := by
  let O (k : ℕ) : ℤ⟦X⟧ := ∏' m : ℕ, (1 - X ^ (k * (2 * m + 1)))
  let P : ℤ⟦X⟧ := ∏' m : ℕ, (1 + X ^ (2 * m + 1))
  have hm (k c : ℕ) (hk : 0 < k) :
      Multipliable fun m : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (2 * m + c)) := by
    simp_rw [sub_eq_add_neg]
    apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    simp only [order_neg, order_X_pow]
    exact ENat.tendsto_natCast_nhds_top.comp <| Filter.tendsto_atTop_mono
      (fun m => by change m ≤ k * (2 * m + c); nlinarith) (Filter.tendsto_id)
  have hs (k : ℕ) (hk : 0 < k) : O k * 𝔣 (2 * k) = 𝔣 k := by
    simpa [O, qEulerProduct, show ∀ m : ℕ, k * (2 * m + 1 + 1) = 2 * k * (m + 1)
      from fun m => by ring] using
      tprod_even_mul_odd (f := fun m : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (m + 1)))
        (hm k 1 hk) (by simpa [Nat.add_assoc] using hm k 2 hk)
  have hP : HasProd (fun m : ℕ => (1 : ℤ⟦X⟧) + X ^ (2 * m + 1)) P := by
    apply Multipliable.hasProd
    apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    simp only [order_X_pow]
    exact ENat.tendsto_natCast_nhds_top.comp <| Filter.tendsto_atTop_mono
      (fun m => by change m ≤ 2 * m + 1; omega) Filter.tendsto_id
  have hPO : P * O 1 = O 2 := by
    exact (hP.mul (hm 1 1 (by decide)).hasProd).unique <|
      ((hm 2 1 (by decide)).hasProd).congr_fun fun m => by
        simp only [one_mul]
        ring
  have hcont : Continuous (rescale (-1 : ℤ)) := by
    rw [continuous_iff_continuousAt]
    intro F
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    simpa only [coeff_rescale, ContinuousAt] using
      (WithPiTopology.continuous_coeff ℤ n).continuousAt.const_mul ((-1 : ℤ) ^ n)
  have ht : rescale (-1 : ℤ) (O 1) = P := by
    have h := ((hm 1 1 (by decide)).hasProd).map (rescale (-1 : ℤ)) hcont
    apply h.unique
    exact hP.congr_fun fun m => by
      simp [map_sub, map_pow, rescale_X, pow_add, pow_mul]
  have he : rescale (-1 : ℤ) (𝔣 2) = 𝔣 2 := by
    rw [qEulerProduct_eq_expand 2 (by decide)]
    exact rescale_even_expansion 1 (by decide) _
  have htw : rescale (-1 : ℤ) (𝔣 1) = P * 𝔣 2 := by
    rw [← hs 1 (by decide), map_mul, ht, he]
  rw [htw, ← hs 1 (by decide)]
  calc
    _ = (P * O 1) * 𝔣 4 * 𝔣 2 ^ 2 := by ring
    _ = 𝔣 2 ^ 3 := by rw [hPO, hs 2 (by decide)]; ring


private lemma theta_parity_split :
    squareThetaSeries = expand 4 (by decide) squareThetaSeries +
      2 * X * expand 8 (by decide) triangularThetaSeries := by
  classical
  have htri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  ext n
  obtain _ | n := n
  · simp [coeff_zero_eq_constantCoeff_apply]
  rw [mul_assoc, map_add, coeff_ofNat_mul, X_mul, coeff_succ_mul_X, coeff_expand, coeff_expand,
    coeff_squareThetaSeries, coeff_squareThetaSeries, coeff_triangularThetaSeries]
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
  by_cases h4 : 4 ∣ n + 1
  · have h8 : ¬ 8 ∣ n := by omega
    rw [ite_eq_left h4, ite_eq_right h8, mul_zero, add_zero]
    have hn : (n + 1) / 4 ≠ 0 := by omega
    rw [ite_eq_right hn]
    congr 1
    apply propext
    constructor
    · intro hm
      obtain ⟨m, hm, he⟩ := Finset.mem_image.mp hm
      obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hm
      have heven : 2 ∣ m := by
        apply Nat.prime_two.dvd_of_dvd_pow
        exact dvd_trans (by decide : 2 ∣ 4) (he ▸ h4)
      obtain ⟨k, rfl⟩ := heven
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, ?_⟩
      · have hk : k ^ 2 = (n + 1) / 4 := by nlinarith [Nat.mul_div_cancel' h4]
        rw [← hk]
        exact Nat.le_self_pow (by decide) k
      · nlinarith [Nat.mul_div_cancel' h4]
    · intro hk
      obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hk
      obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hk
      refine Finset.mem_image.mpr ⟨2 * k, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
      · have hn : n + 1 = 4 * k ^ 2 := by omega
        nlinarith
      · nlinarith [Nat.mul_div_cancel' h4]
  · rw [ite_eq_right h4, zero_add]
    by_cases h8 : 8 ∣ n
    · rw [ite_eq_left h8]
      have hs : n + 1 ∈ (Finset.Icc 1 (n + 1)).image (fun m => m ^ 2) ↔
          n / 8 ∈ (Finset.range (n / 8 + 1)).image (fun k => k * (k + 1) / 2) := by
        constructor
        · intro hm
          obtain ⟨m, hm, he⟩ := Finset.mem_image.mp hm
          have ho : m % 2 = 1 := by
            have hnot : ¬ 2 ∣ m := by
              rintro ⟨k, rfl⟩
              apply h4
              rw [← he, mul_pow]
              exact dvd_mul_right 4 (k ^ 2)
            omega
          let k := m / 2
          have hm' : m = 2 * k + 1 := by omega
          have hk := htri k
          have ht : k * (k + 1) / 2 = n / 8 := by rw [hm'] at he; nlinarith [Nat.mul_div_cancel' h8]
          refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, ht⟩
          nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) k]
        · intro hk
          obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hk
          have ht := htri k
          have hn : n + 1 = (2 * k + 1) ^ 2 := by nlinarith [Nat.mul_div_cancel' h8]
          refine Finset.mem_image.mpr ⟨2 * k + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hn.symm⟩
          rw [hn]
          exact Nat.le_self_pow (by decide) _
      by_cases hn : n + 1 ∈ (Finset.Icc 1 (n + 1)).image (fun m => m ^ 2)
      · simp [hn, hs.mp hn]
      · simp [hn, hs.not.mp hn]
    · rw [ite_eq_right h8, mul_zero]
      have hs : n + 1 ∉ (Finset.Icc 1 (n + 1)).image (fun m => m ^ 2) := by
        intro hm
        obtain ⟨m, hm, he⟩ := Finset.mem_image.mp hm
        have hnot : ¬ 2 ∣ m := by
          rintro ⟨k, rfl⟩
          apply h4
          rw [← he, mul_pow]
          exact dvd_mul_right 4 (k ^ 2)
        have hm' : m = 2 * (m / 2) + 1 := by omega
        have ht := htri (m / 2)
        apply h8
        refine ⟨(m / 2) * (m / 2 + 1) / 2, ?_⟩
        rw [hm'] at he
        nlinarith
      rw [ite_eq_right hs]

private lemma theta_products :
    rescale (-1 : ℤ) squareThetaSeries * 𝔣 2 = 𝔣 1 ^ 2 ∧
      squareThetaSeries * 𝔣 1 ^ 2 * 𝔣 4 ^ 2 = 𝔣 2 ^ 5 := by
  let G := Nat.Partition.genFun (fun _ _ ↦ (2 : ℤ))
  have hG : G * 𝔣 1 ^ 2 = 𝔣 2 := by
    simpa only [qEulerProduct_one, qEulerProduct_eq_expand 2 (by decide)] using
      overpartition_genFun_mul_pentagonalSeries_sq
  have hT : squareThetaSeries * rescale (-1 : ℤ) G = 1 :=
    overpartitionOdd_square_recurrence.theta_mul_rescale_genFun
  have he : rescale (-1 : ℤ) (𝔣 2) = 𝔣 2 := by
    rw [qEulerProduct_eq_expand 2 (by decide)]
    exact rescale_even_expansion 1 (by decide) _
  have hres := congrArg (rescale (-1 : ℤ)) hG
  rw [map_mul, map_pow, he] at hres
  have htf : squareThetaSeries * 𝔣 2 = rescale (-1 : ℤ) (𝔣 1) ^ 2 := by
    rw [← hres, ← mul_assoc, hT, one_mul]
  constructor
  · have h := congrArg (rescale (-1 : ℤ)) htf
    simpa [map_mul, map_pow, he, rescale_rescale] using h
  · have hu : IsUnit (𝔣 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct (by decide : 1 ≤ 2)]
      exact isUnit_one
    apply mul_left_cancel₀ hu.ne_zero
    calc
      _ = (squareThetaSeries * 𝔣 2) * 𝔣 1 ^ 2 * 𝔣 4 ^ 2 := by ring
      _ = (rescale (-1 : ℤ) (𝔣 1) * 𝔣 1 * 𝔣 4) ^ 2 := by rw [htf]; ring
      _ = _ := by rw [twisted_euler_pair]; ring

private lemma cubic_base_three (n : ℕ) :
    regularCubicOverlinedCount 3 (8 * n + 1) ≡ 2 * coeff n (𝔣 1 * 𝔣 3) [ZMOD 3] := by
  let T := squareThetaSeries
  let U := triangularThetaSeries
  let S := rescale (-1 : ℤ) T
  have hS : S = expand 4 (by decide) T - 2 * X * expand 8 (by decide) U := by
    have h := congrArg (rescale (-1 : ℤ)) theta_parity_split
    simpa [S, T, U, map_add, map_mul, rescale_neg_one_X,
      rescale_even_expansion 2 (by decide), rescale_even_expansion 4 (by decide), map_ofNat,
      sub_eq_add_neg] using h
  have hU : expand 8 (by decide) U * 𝔣 8 = 𝔣 16 ^ 2 := by
    have h : U * 𝔣 1 = 𝔣 2 ^ 2 := by
      simpa only [U, qEulerProduct_one, qEulerProduct_eq_expand 2 (by decide)] using
        triangularThetaSeries_mul_pentagonal
    simpa only [map_mul, map_pow,
      expand_qEulerProduct 8 1 (by decide) (by decide),
      expand_qEulerProduct 8 2 (by decide) (by decide)] using
      congrArg (expand 8 (by decide)) h
  have hT : expand 4 (by decide) T * 𝔣 4 ^ 2 * 𝔣 16 ^ 2 = 𝔣 8 ^ 5 := by
    simpa only [T, map_mul, map_pow, expand_qEulerProduct 4 1 (by decide) (by decide),
      expand_qEulerProduct 4 4 (by decide) (by decide),
      expand_qEulerProduct 4 2 (by decide) (by decide)] using
      congrArg (expand 4 (by decide)) theta_products.2
  have hcross : expand 4 (by decide) T * 𝔣 4 ^ 2 * expand 8 (by decide) U = 𝔣 8 ^ 4 := by
    have hu : IsUnit (𝔣 8) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct (by decide : 1 ≤ 8)]
      exact isUnit_one
    apply mul_right_cancel₀ hu.ne_zero
    calc
      _ = expand 4 (by decide) T * 𝔣 4 ^ 2 * (expand 8 (by decide) U * 𝔣 8) := by ring
      _ = _ := by rw [hU, hT]; ring
  let E : ℤ⟦X⟧ := expand 2 (by decide) T ^ 2 * 𝔣 2 ^ 2 +
    4 * X * expand 4 (by decide) U ^ 2 * 𝔣 2 ^ 2
  have hseries : S ^ 2 * 𝔣 4 ^ 2 = expand 2 (by decide) E - 4 * X * 𝔣 8 ^ 4 := by
    rw [hS]
    dsimp [E]
    simp only [map_add, map_mul, map_pow, map_ofNat, expand_X, ← expand_mul,
      expand_qEulerProduct 2 2 (by decide) (by decide)]
    linear_combination -4 * X * hcross
  have hA : red 3 (regularCubicOverlinedSeries 3) = red 3 (S ^ 2 * 𝔣 4 ^ 2) := by
    have hu : IsUnit (red 3 (𝔣 2)) := by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct (by decide : 1 ≤ 2)]
      exact isUnit_one
    apply mul_right_cancel₀ (hu.pow 2).ne_zero
    have hst := congrArg (red 3) theta_products.1
    simp only [map_mul, map_pow] at hst
    dsimp [S, T]
    simp only [map_mul, map_pow]
    linear_combination cubic_reduce_three - red 3 (𝔣 4) ^ 2 *
      (red 3 (rescale (-1 : ℤ) squareThetaSeries) * red 3 (𝔣 2) + red 3 (𝔣 1) ^ 2) * hst
  have hc : coeff (8 * n + 1) (S ^ 2 * 𝔣 4 ^ 2) = -4 * coeff n (𝔣 1 ^ 4) := by
    rw [hseries, map_sub, coeff_expand_of_not_dvd 2 (by decide) E (by omega),
      mul_assoc, coeff_ofNat_mul, X_mul, coeff_succ_mul_X]
    rw [qEulerProduct_eq_expand 8 (by decide), ← qEulerProduct_one, ← map_pow, coeff_expand_mul]
    ring
  have he : red 3 (𝔣 1 ^ 4) = red 3 (𝔣 1 * 𝔣 3) := by
    simp only [map_pow, map_mul, euler_frobenius 3 1 (by decide)]
    ring
  have ha := congrArg (coeff (8 * n + 1)) hA
  have hf := congrArg (coeff n) he
  simp only [red, coeff_map, Int.coe_castRingHom] at ha hf
  rw [hc] at ha
  apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
  change ((regularCubicOverlinedCount 3 (8 * n + 1) : ℤ) : ZMod 3) = _
  simpa only [regularCubicOverlinedCount, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
    show (-4 : ZMod 3) = 2 by decide,
    hf] using ha

private lemma cubic_base_six (n : ℕ) :
    regularCubicOverlinedCount 3 (8 * n + 1) ≡ 2 * coeff n (𝔣 1 * 𝔣 3) [ZMOD 6] := by
  have h2 := cubic_odd_even (4 * n)
  have h3 := cubic_base_three n
  simp only [show 2 * (4 * n) + 1 = 8 * n + 1 by ring] at h2
  unfold Int.ModEq at *
  omega


private noncomputable abbrev pentTheta : ℤ⟦X⟧ := X * expand 24 (by decide) (𝔣 1)

private noncomputable abbrev pentThetaThree : ℤ⟦X⟧ := expand 3 (by decide) pentTheta

private lemma pentTheta_at (k : ℤ) :
    coeff (24 * pentagonal k + 1) pentTheta = (k.negOnePow : ℤ) := by
  rw [pentTheta, X_mul, coeff_succ_mul_X, coeff_expand_mul, qEulerProduct_one,
    coeff_pentagonalSeries_pentagonal]
  norm_cast

private lemma pentTheta_support (m : ℕ) (hm : coeff m pentTheta ≠ 0) :
    ∃ k : ℤ, m = 24 * pentagonal k + 1 := by
  classical
  obtain _ | m := m
  · simp [pentTheta] at hm
  rw [pentTheta, X_mul, coeff_succ_mul_X, coeff_expand] at hm
  split_ifs at hm with h
  · obtain ⟨i, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 24)] at hm
    have hi : i ∈ Set.range pentagonal := by
      by_contra h
      exact hm (qEulerProduct_one ▸ coeff_pentagonalSeries_eq_zero ℤ h)
    obtain ⟨k, rfl⟩ := hi
    exact ⟨k, rfl⟩
  · contradiction

private lemma prime_multiplier (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ a b : ℤ, (a = p ∨ a = -(p : ℤ)) ∧ a = 6 * b + 1 := by
  have hprime : p.Prime := Fact.out
  have h2 : ¬ 2 ∣ p := fun h => by have := hprime.eq_one_or_self_of_dvd 2 h; omega
  have h3 : ¬ 3 ∣ p := fun h => by have := hprime.eq_one_or_self_of_dvd 3 h; omega
  have hr : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hr with hr | hr
  · exact ⟨p, (p / 6 : ℕ), Or.inl rfl, by exact_mod_cast (show p = 6 * (p / 6) + 1 by omega)⟩
  · refine ⟨-(p : ℤ), -(p / 6 : ℕ) - 1, Or.inr rfl, ?_⟩
    have he : (p : ℤ) = 6 * (p / 6 : ℕ) + 5 := by exact_mod_cast (show p = 6 * (p / 6) + 5 by omega)
    linarith

private lemma pentTheta_scale (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-3) = -1) (a b : ℤ)
    (hap : a = p ∨ a = -(p : ℤ)) (hab : a = 6 * b + 1) (m : ℕ) :
    coeff (p ^ 2 * m) pentTheta = (b.negOnePow : ℤ) * coeff m pentTheta := by
  have hsq (k : ℤ) : 24 * (pentagonal k : ℤ) + 1 = (6 * k - 1) ^ 2 := by
    nlinarith only [two_mul_natCast_pentagonal k]
  have ha2 : a ^ 2 = (p : ℤ) ^ 2 := by rcases hap with rfl | rfl <;> simp
  have ha0 : a ≠ 0 := by rcases hap with rfl | rfl <;> omega
  have hf (k : ℤ) : p ^ 2 * (24 * pentagonal k + 1) = 24 * pentagonal (a * k - b) + 1 := by
    have h : (p : ℤ) ^ 2 * (24 * (pentagonal k : ℤ) + 1) =
        24 * (pentagonal (a * k - b) : ℤ) + 1 := by
      rw [hsq, hsq, ← ha2, hab]
      ring
    exact_mod_cast h
  have hsign (k : ℤ) : ((a * k - b).negOnePow : ℤ) =
      (b.negOnePow : ℤ) * (k.negOnePow : ℤ) := by
    have he : (a * k).negOnePow = k.negOnePow := by
      apply (Int.negOnePow_eq_iff _ _).mpr
      exact ⟨3 * b * k, by rw [hab]; ring⟩
    rw [Int.negOnePow_sub, he, Units.val_mul, mul_comm]
  by_cases hm : coeff m pentTheta = 0
  · rw [hm, mul_zero]
    by_contra hne
    obtain ⟨k, hk⟩ := pentTheta_support _ hne
    have hnorm : (6 * k - 1) ^ 2 = (p : ℤ) ^ 2 * m := by
      have he : (p : ℤ) ^ 2 * m = 24 * (pentagonal k : ℤ) + 1 := by exact_mod_cast hk
      linarith [hsq k]
    have hd : (p : ℤ) ∣ 6 * k - 1 := by
      apply (inert_coordinates p hleg (6 * k - 1) 0 ?_).1
      simpa using hnorm ▸ dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) (m : ℤ)
    have hda : a ∣ 6 * k - 1 := by rcases hap with rfl | rfl <;> simpa using hd
    obtain ⟨z, hz⟩ := hda
    have hz6 : z % 6 = 5 := by
      have he := congrArg (fun x : ℤ => x % 6) hz
      rw [Int.mul_emod, hab] at he
      norm_num at he
      omega
    let j := (z + 1) / 6
    have hzj : z = 6 * j - 1 := by omega
    have hmj : m = 24 * pentagonal j + 1 := by
      have he : (m : ℤ) = 24 * (pentagonal j : ℤ) + 1 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 ha0)
        calc
          a ^ 2 * (m : ℤ) = (6 * k - 1) ^ 2 := by rw [ha2, hnorm]
          _ = a ^ 2 * (24 * (pentagonal j : ℤ) + 1) := by rw [hz, hzj, hsq]; ring
      exact_mod_cast he
    rw [hmj, pentTheta_at] at hm
    exact (Units.ne_zero j.negOnePow) hm
  · obtain ⟨k, rfl⟩ := pentTheta_support m hm
    rw [hf, pentTheta_at, pentTheta_at, hsign]


private lemma pentThetaThree_scale (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-3) = -1) (a b : ℤ)
    (hap : a = p ∨ a = -(p : ℤ)) (hab : a = 6 * b + 1) (m : ℕ) :
    coeff (p ^ 2 * m) pentThetaThree = (b.negOnePow : ℤ) * coeff m pentThetaThree := by
  have h3 : ¬ 3 ∣ p ^ 2 := by
    intro h
    have hd := Nat.prime_three.dvd_of_dvd_pow h
    have hprime : p.Prime := Fact.out
    have := hprime.eq_one_or_self_of_dvd 3 hd
    omega
  by_cases hm : 3 ∣ m
  · obtain ⟨k, rfl⟩ := hm
    rw [Nat.mul_left_comm, pentThetaThree, coeff_expand_mul, coeff_expand_mul,
      pentTheta_scale p hp hleg a b hap hab]
  · have hpm : ¬ 3 ∣ p ^ 2 * m := fun h => (Nat.prime_three.dvd_mul.mp h).elim h3 hm
    rw [pentThetaThree, coeff_expand_of_not_dvd _ _ _ hm,
      coeff_expand_of_not_dvd _ _ _ hpm, mul_zero]

private lemma norm_prime_descent (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-3) = -1) (k : ℕ) (hk : p ∣ k) :
    coeff k (pentTheta * pentThetaThree) =
      coeff k (expand (p ^ 2) (by positivity) (pentTheta * pentThetaThree)) := by
  obtain ⟨a, b, hap, hab⟩ := prime_multiplier p hp
  have heps : (b.negOnePow : ℤ) * (b.negOnePow : ℤ) = 1 := by
    exact congrArg Units.val (Int.units_mul_self b.negOnePow)
  rw [map_mul (expand (p ^ 2) _) pentTheta pentThetaThree,
    coeff_mul k pentTheta pentThetaThree,
    coeff_mul k (expand (p ^ 2) _ pentTheta) (expand (p ^ 2) _ pentThetaThree)]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  have hsum : i + j = k := Finset.mem_antidiagonal.mp hij
  by_cases hdiv : p ^ 2 ∣ i ∧ p ^ 2 ∣ j
  · obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hdiv
    rw [coeff_expand_mul, coeff_expand_mul,
      pentTheta_scale p hp hleg a b hap hab,
      pentThetaThree_scale p hp hleg a b hap hab]
    calc
      _ = ((b.negOnePow : ℤ) * (b.negOnePow : ℤ)) *
          (coeff u pentTheta * coeff v pentThetaThree) := by ring
      _ = _ := by rw [heps, one_mul]
  · have hzero : coeff i pentTheta * coeff j pentThetaThree = 0 := by
      by_contra hne
      obtain ⟨u, hu⟩ := pentTheta_support i (left_ne_zero_of_mul hne)
      have hj : 3 ∣ j := by
        by_contra h
        exact right_ne_zero_of_mul hne (coeff_expand_of_not_dvd 3 (by decide) pentTheta h)
      obtain ⟨q, rfl⟩ := hj
      have hq : coeff q pentTheta ≠ 0 := by
        simpa only [pentThetaThree, coeff_expand_mul] using right_ne_zero_of_mul hne
      obtain ⟨v, hv⟩ := pentTheta_support q hq
      have hix : (i : ℤ) = (6 * u - 1) ^ 2 := by
        rw [hu]
        push_cast
        nlinarith only [two_mul_natCast_pentagonal u]
      have hqy : (q : ℤ) = (6 * v - 1) ^ 2 := by
        rw [hv]
        push_cast
        nlinarith only [two_mul_natCast_pentagonal v]
      have hxy : (p : ℤ) ∣ (6 * u - 1) ^ 2 + 3 * (6 * v - 1) ^ 2 := by
        rw [← hix, ← hqy]
        have he : (p : ℤ) ∣ (i + 3 * q : ℕ) := by exact_mod_cast (hsum ▸ hk)
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using he
      obtain ⟨hx, hy⟩ := inert_coordinates p hleg _ _ hxy
      have hi : p ^ 2 ∣ i := by
        have he : (p : ℤ) ^ 2 ∣ (i : ℤ) := hix ▸ pow_dvd_pow_of_dvd hx 2
        exact_mod_cast he
      have hj : p ^ 2 ∣ 3 * q := by
        have he : (p : ℤ) ^ 2 ∣ (q : ℤ) := hqy ▸ pow_dvd_pow_of_dvd hy 2
        have ht := dvd_mul_of_dvd_right he (3 : ℤ)
        exact_mod_cast ht
      exact hdiv ⟨hi, hj⟩
    rw [hzero, eq_comm]
    by_cases hi : p ^ 2 ∣ i
    · rw [coeff_expand_of_not_dvd _ _ _ (show ¬ p ^ 2 ∣ j from fun hj => hdiv ⟨hi, hj⟩), mul_zero]
    · rw [coeff_expand_of_not_dvd _ _ _ hi, zero_mul]

private lemma norm_iterated_descent (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-3) = -1) (δ m : ℕ) :
    coeff (p ^ (2 * δ) * m) (pentTheta * pentThetaThree) =
      coeff m (pentTheta * pentThetaThree) := by
  induction δ with
  | zero => simp
  | succ δ ih =>
    rw [show p ^ (2 * (δ + 1)) * m = p ^ 2 * (p ^ (2 * δ) * m) by
      rw [Nat.mul_succ, pow_add]; ring]
    rw [norm_prime_descent p hp hleg _ (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) _),
      coeff_expand_mul, ih]

private lemma norm_euler_coeff (n : ℕ) :
    coeff (24 * n + 4) (pentTheta * pentThetaThree) = coeff n (𝔣 1 * 𝔣 3) := by
  have hs : pentTheta * pentThetaThree = expand 24 (by decide) (𝔣 1 * 𝔣 3) * X ^ 4 := by
    rw [pentThetaThree, pentTheta, map_mul, expand_X, map_mul,
      ← expand_mul]
    have hc : expand 72 (by decide) (𝔣 1) = expand 24 (by decide) (𝔣 3) := by
      rw [← expand_qEulerProduct 3 1 (by decide) (by decide), ← expand_mul]
    rw [hc]
    ring
  rw [hs, coeff_mul_X_pow, coeff_expand_mul]


private lemma prime_even_power_residue (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (δ : ℕ) :
    p ^ (2 * δ) % 6 = 1 := by
  obtain ⟨a, b, hap, hab⟩ := prime_multiplier p hp
  have ha2 : a ^ 2 = (p : ℤ) ^ 2 := by rcases hap with rfl | rfl <;> simp
  have ha6 : a % 6 = 1 := by omega
  have hsq : p ^ 2 % 6 = 1 := by
    have he : (p : ℤ) ^ 2 % 6 = 1 := by rw [← ha2, sq, Int.mul_emod, ha6]; norm_num
    exact_mod_cast he
  rw [pow_mul, Nat.pow_mod, hsq, one_pow]
  norm_num

private lemma first_progression (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-3) = -1) (δ n : ℕ) :
    regularCubicOverlinedCount 3 (8 * p ^ (2 * δ) * n + (4 * p ^ (2 * δ) - 1) / 3) ≡
      2 * coeff n (𝔣 1 * 𝔣 3) [ZMOD 6] := by
  let P := p ^ (2 * δ)
  let B := P * n + P / 6
  have hr : P % 6 = 1 := prime_even_power_residue p hp δ
  have hidx : 8 * P * n + (4 * P - 1) / 3 = 8 * B + 1 := by
    have h : (4 * P - 1) / 3 = 8 * (P / 6) + 1 := by omega
    dsimp [B]
    rw [h]
    ring
  have hnorm : 24 * B + 4 = P * (24 * n + 4) := by
    dsimp [B]
    nlinarith [show P = 6 * (P / 6) + 1 by omega]
  have hc : coeff B (𝔣 1 * 𝔣 3) = coeff n (𝔣 1 * 𝔣 3) := by
    rw [← norm_euler_coeff B, hnorm, norm_iterated_descent p hp hleg δ, norm_euler_coeff]
  simpa only [← hidx, hc] using cubic_base_six B

private lemma second_progression (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-3) = -1) (δ n t : ℕ) (ht : 1 ≤ t) (htp : t ≤ p - 1) :
    regularCubicOverlinedCount 3 (8 * p ^ (2 * δ + 2) * n + 8 * p ^ (2 * δ + 1) * t +
      (4 * p ^ (2 * δ + 2) - 1) / 3) ≡ 0 [ZMOD 6] := by
  let P := p ^ (2 * δ)
  let R := p ^ (2 * δ + 2)
  let Q := p ^ (2 * δ + 1)
  let B := R * n + Q * t + R / 6
  let M := p ^ 2 * (24 * n + 4) + 24 * p * t
  have hR : R = P * p ^ 2 := by dsimp [R, P]; rw [pow_add]
  have hQ : Q = P * p := by dsimp [Q, P]; rw [pow_add, pow_one]
  have hr : R % 6 = 1 := by
    simpa only [Nat.mul_succ] using prime_even_power_residue p hp (δ + 1)
  have hidx : 8 * R * n + 8 * Q * t + (4 * R - 1) / 3 = 8 * B + 1 := by
    have h : (4 * R - 1) / 3 = 8 * (R / 6) + 1 := by omega
    dsimp [B]
    rw [h]
    ring
  have hnorm : 24 * B + 4 = P * M := by
    calc
      _ = 24 * (R * n + Q * t) + 4 * R := by
        dsimp [B]
        nlinarith [show R = 6 * (R / 6) + 1 by omega]
      _ = _ := by dsimp [M]; rw [hR, hQ]; ring
  have hprime : p.Prime := Fact.out
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have h24 : ¬ p ∣ 24 := by
    intro h
    rw [show 24 = 2 ^ 3 * 3 by norm_num] at h
    rcases hprime.dvd_mul.mp h with h | h
    · exact h2 (hprime.dvd_of_dvd_pow h)
    · exact h3 h
  have hnt : ¬ p ∣ t := fun h => by have := Nat.le_of_dvd (by omega : 0 < t) h; omega
  have hpM : p ∣ M := by
    dsimp [M]
    apply dvd_add
    · exact dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left p 24) t
  have hnot : ¬ p ^ 2 ∣ M := by
    intro h
    have hterm : p ^ 2 ∣ 24 * p * t := by
      exact (Nat.dvd_add_iff_right (dvd_mul_right (p ^ 2) (24 * n + 4))).mpr h
    obtain ⟨q, hq⟩ := hterm
    have hd : p ∣ 24 * t := by
      refine ⟨q, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hprime.pos
      nlinarith [hq]
    exact (hprime.dvd_mul.mp hd).elim h24 hnt
  have hzero : coeff B (𝔣 1 * 𝔣 3) = 0 := by
    rw [← norm_euler_coeff B, hnorm, norm_iterated_descent p hp hleg δ,
      norm_prime_descent p hp hleg M hpM, coeff_expand_of_not_dvd _ _ _ hnot]
  simpa only [← hidx, hzero, mul_zero] using cubic_base_six B

/-- **Congruences modulo 6 for 3-regular cubic partitions with odd parts overlined.** Let
$a_3(n)$ be the number of $3$-regular cubic partitions of $n$ with odd parts overlined, and let
$f_k = \prod_{m \ge 1} (1 - q^{km})$. Let $p \ge 5$ be a prime with Legendre symbol
$\left(\frac{-3}{p}\right) = -1$, and let $\delta \ge 0$. Then for every $n \ge 0$,
$$a_3\left(8p^{2\delta} n + \frac{4p^{2\delta} - 1}{3}\right) \equiv 2c_n \pmod 6,$$
where $c_n$ is the coefficient of $q^n$ in $f_1 f_3$, and for all $n \ge 0$ and all $t$ with
$1 \le t \le p - 1$,
$$a_3\left(8p^{2\delta+2} n + 8p^{2\delta+1} t + \frac{4p^{2\delta+2} - 1}{3}\right)
\equiv 0 \pmod 6.$$
The divisions by $3$ are exact.

Source: Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular Cubic
Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101, Theorem 7, eq. (46)
and the unnumbered congruence after it (`integers-2024-A101-thm-7`). -/
public theorem regularCubicOverlinedCount_three_prime_mod_six (p : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hleg : legendreSym p (-3) = -1) (δ : ℕ) :
    (∀ n : ℕ, regularCubicOverlinedCount 3 (8 * p ^ (2 * δ) * n + (4 * p ^ (2 * δ) - 1) / 3) ≡
        2 * coeff n (𝔣 1 * 𝔣 3) [ZMOD 6]) ∧
      ∀ n t : ℕ, 1 ≤ t → t ≤ p - 1 →
        regularCubicOverlinedCount 3 (8 * p ^ (2 * δ + 2) * n + 8 * p ^ (2 * δ + 1) * t +
          (4 * p ^ (2 * δ + 2) - 1) / 3) ≡ 0 [ZMOD 6]
    := by
  exact ⟨first_progression p hp hleg δ, second_progression p hp hleg δ⟩


end

end MetaMathlibExt
