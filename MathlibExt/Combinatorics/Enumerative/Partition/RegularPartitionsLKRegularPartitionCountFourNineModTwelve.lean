/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLK
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKF3SqDivF1SqTwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKF9DivF1TwoDissection

/-!
# Congruences modulo twelve for `(4, 9)`-regular partitions

The partition generating function and Euler-product dissections give congruences modulo
three and four. Three initial progressions and an internal congruence modulo four establish
the family indexed by powers of two.

Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Theorem 3 (`jis-2025-25.6.1-thm-3`).
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

private noncomputable def f (p k : ℕ) : (ZMod p)⟦X⟧ :=
  map (Int.castRingHom (ZMod p)) (qEulerProduct k)

private noncomputable def j (p k : ℕ) : (ZMod p)⟦X⟧ := invOfUnit (f p k) 1

private lemma f_j (p k : ℕ) (hk : 0 < k) : f p k * j p k = 1 := by
  apply mul_invOfUnit
  simp only [f, ← coeff_zero_eq_constantCoeff, coeff_map]
  rw [coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct hk]
  simp

private lemma expand_f (p a k : ℕ) (ha : a ≠ 0) (hk : k ≠ 0) :
    expand a ha (f p k) = f p (a * k) := by
  simp only [f, ← map_expand, expand_qEulerProduct a k ha hk]

private lemma expand_j (p a k : ℕ) (ha : a ≠ 0) (hk : 0 < k) :
    expand a ha (j p k) = j p (a * k) := by
  have h := congrArg (expand a ha) (f_j p k hk)
  rw [map_mul, map_one, expand_f p a k ha hk.ne'] at h
  have h' := f_j p (a * k) (Nat.mul_pos (Nat.pos_of_ne_zero ha) hk)
  grind

private noncomputable def G (p : ℕ) : (ZMod p)⟦X⟧ :=
  mk fun n => (regularPartitionCount 4 9 n : ZMod p)

private noncomputable def slice {R : Type*} [Semiring R] (r : ℕ) (A : R⟦X⟧) : R⟦X⟧ :=
  mk fun n => coeff (2 * n + r) A

private lemma slice_even {R : Type*} [CommRing R] (A B : R⟦X⟧) :
    slice 0 (expand 2 two_ne_zero A + X * expand 2 two_ne_zero B) = A := by
  ext n
  simp only [slice, coeff_mk, add_zero, map_add, coeff_expand_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, coeff_succ_X_mul,
      coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]

private lemma slice_odd {R : Type*} [CommRing R] (A B : R⟦X⟧) :
    slice 1 (expand 2 two_ne_zero A + X * expand 2 two_ne_zero B) = B := by
  ext n
  simp only [slice, coeff_mk, map_add, coeff_succ_X_mul, coeff_expand_mul]
  rw [coeff_expand_of_not_dvd _ _ _ (by omega), zero_add]

private lemma euler_hasProd (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (i + 1))) (qEulerProduct k) := by
  have hc : Continuous (expand k hk : ℤ⟦X⟧ → ℤ⟦X⟧) := by
    rw [continuous_iff_continuousAt]
    intro A
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    by_cases hd : k ∣ n
    · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff ℤ (n / k)).tendsto A
    · simp [coeff_expand, hd]
  simpa only [Function.comp_def, map_sub, map_one, map_pow, expand_X, ← pow_mul,
    ← qEulerProduct_eq_expand k hk] using
    (WithPiTopology.hasProd_one_sub_X_pow ℤ).map (expand k hk) hc

private lemma euler_multiples_hasProd (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun i : ℕ => if k ∣ i + 1 then (1 : ℤ⟦X⟧) - X ^ (i + 1) else 1)
      (qEulerProduct k) := by
  let shift (i : ℕ) := k * (i + 1) - 1
  have hshift (i : ℕ) : shift i + 1 = k * (i + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.succ_pos i))
  have hinj : Function.Injective shift := by
    intro i m him
    have h := congrArg (· + 1) him
    rw [hshift, hshift, mul_right_inj' hk, Nat.add_right_cancel_iff] at h
    exact h
  refine (hinj.hasProd_iff ?_).mp ?_
  · intro i hi
    have hnd : ¬ k ∣ i + 1 := by
      rintro ⟨m, hm⟩
      refine hi ⟨m - 1, ?_⟩
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm
      rw [← Nat.add_right_cancel_iff (n := 1), hshift,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0), hm]
    simp [hnd]
  · simpa [Function.comp_def, hshift] using euler_hasProd k hk

private lemma regular_generating :
    (mk fun n => (regularPartitionCount 4 9 n : ℤ)) * qEulerProduct 1 *
      qEulerProduct 36 = qEulerProduct 4 * qEulerProduct 9 := by
  have hG := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ
    (fun i => ¬ 4 ∣ i ∧ ¬ 9 ∣ i)
  change HasProd (fun i : ℕ => if ¬ 4 ∣ i + 1 ∧ ¬ 9 ∣ i + 1 then
    ∑' m : ℕ, X ^ ((i + 1) * m) else 1)
    (mk fun n => (regularPartitionCount 4 9 n : ℤ)) at hG
  refine ((hG.mul (euler_hasProd 1 one_ne_zero)).mul
    (euler_multiples_hasProd 36 (by decide))).unique
    (((euler_multiples_hasProd 4 (by decide)).mul
      (euler_multiples_hasProd 9 (by decide))).congr_fun ?_)
  intro i
  have hboth : 36 ∣ i + 1 ↔ 4 ∣ i + 1 ∧ 9 ∣ i + 1 := by
    exact ⟨fun h => ⟨dvd_trans (by decide) h, dvd_trans (by decide) h⟩,
      fun h => (show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases h4 : 4 ∣ i + 1 <;> by_cases h9 : 9 ∣ i + 1 <;>
    simp [hboth, h4, h9]
  simpa only [pow_mul] using WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
    (f := (X : ℤ⟦X⟧) ^ (i + 1)) (by simp)

private lemma G_product (p : ℕ) : G p * f p 1 * f p 36 = f p 4 * f p 9 := by
  have h := congrArg (map (Int.castRingHom (ZMod p))) regular_generating
  have hg : map (Int.castRingHom (ZMod p))
      (mk fun n => (regularPartitionCount 4 9 n : ℤ)) = G p := by
    ext n
    simp [G]
  simpa only [map_mul, hg, f] using h

private lemma G_dissection (p : ℕ) :
    G p = expand 2 two_ne_zero
        (f p 2 * f p 1 * f p 6 ^ 4 * f p 9 * j p 1 ^ 3 * j p 3 * j p 6 * j p 18 ^ 2) +
      X * expand 2 two_ne_zero (f p 2 ^ 3 * f p 3 * j p 1 ^ 3 * j p 6) := by
  have hg : G p = f p 4 * f p 9 * j p 1 * j p 36 := by
    have h := G_product p
    have h1 := f_j p 1 (by decide)
    have h36 := f_j p 36 (by decide)
    grind
  have hd : f p 9 * f p 2 ^ 3 * f p 6 * f p 12 * f p 36 =
      f p 1 * f p 2 * f p 12 ^ 4 * f p 18 +
        X * f p 1 * f p 4 ^ 2 * f p 6 ^ 2 * f p 36 ^ 2 := by
    simpa only [f, map_mul, map_pow, map_add, map_X] using
      congrArg (map (Int.castRingHom (ZMod p))) f9_div_f1_two_dissection
  have h1 := f_j p 1 (by decide)
  have h2 := f_j p 2 (by decide)
  have h6 := f_j p 6 (by decide)
  have h12 := f_j p 12 (by decide)
  have h36 := f_j p 36 (by decide)
  simp only [map_mul, map_pow, expand_f p 2 2 two_ne_zero (by decide),
    expand_f p 2 1 two_ne_zero one_ne_zero, expand_f p 2 6 two_ne_zero (by decide),
    expand_f p 2 9 two_ne_zero (by decide), expand_f p 2 3 two_ne_zero (by decide),
    expand_j p 2 1 two_ne_zero (by decide), expand_j p 2 3 two_ne_zero (by decide),
    expand_j p 2 6 two_ne_zero (by decide), expand_j p 2 18 two_ne_zero (by decide)]
  rw [hg]
  have h := congrArg (fun A => A * f p 4 * j p 1 * j p 2 ^ 3 *
    j p 6 * j p 12 * j p 36 ^ 2) hd
  convert h using 1 <;> clear h hd hg <;> grind

private lemma G_odd (p : ℕ) :
    slice 1 (G p) = f p 2 ^ 3 * f p 3 * j p 1 ^ 3 * j p 6 := by
  rw [G_dissection, slice_odd]

private lemma f_cube (k : ℕ) (hk : 0 < k) : f 3 k ^ 3 = f 3 (3 * k) := by
  ext n
  simp only [f, ← map_pow, coeff_map, Int.coe_castRingHom]
  apply (ZMod.intCast_eq_intCast_iff _ _ 3).mpr
  simpa [mul_comm k] using qEulerProduct_iterated_primePower_congruence 3 1 k 1 1
    (by decide) hk (by decide) (by decide) (by decide) n

private lemma regular_odd_mod_three (n : ℕ) (hn : 0 < n) :
    regularPartitionCount 4 9 (2 * n + 1) ≡ 0 [MOD 3] := by
  have h := G_odd 3
  have h1 := f_j 3 1 (by decide)
  have h3 := f_j 3 3 (by decide)
  have h6 := f_j 3 6 (by decide)
  have hc1 := f_cube 1 (by decide)
  have hc2 := f_cube 2 (by decide)
  have ho : slice 1 (G 3) = 1 := by grind
  have hz : (regularPartitionCount 4 9 (2 * n + 1) : ZMod 3) = 0 := by
    simpa only [slice, G, coeff_mk, coeff_one, ite_eq_right hn.ne'] using congrArg (coeff n) ho
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hz)

private lemma f_four (k : ℕ) (hk : 0 < k) : f 4 k ^ 4 = f 4 (2 * k) ^ 2 := by
  simpa only [f, mul_one] using map_qEulerProduct_pow_mul_four_zmod_four k 1 hk

private lemma G_odd_four : slice 1 (G 4) = f 4 1 * f 4 2 * f 4 3 * j 4 6 := by
  have h := G_odd 4
  have h1 := f_j 4 1 (by decide)
  have h2 := f_j 4 2 (by decide)
  have hc := f_four 1 (by decide)
  grind

private noncomputable def E : (ZMod 4)⟦X⟧ :=
  f 4 1 ^ 2 * f 4 4 ^ 2 * j 4 2 ^ 2 * j 4 3 ^ 2

private lemma odd_four_dissection :
    slice 1 (G 4) = expand 2 two_ne_zero E +
      X * expand 2 two_ne_zero (-f 4 12 ^ 2 * j 4 6 ^ 2) := by
  rw [G_odd_four]
  have hd : f 4 1 * f 4 3 * f 4 2 * f 4 4 ^ 2 * f 4 6 * f 4 8 ^ 2 *
      f 4 12 ^ 2 * f 4 24 ^ 2 =
      f 4 2 ^ 2 * f 4 8 ^ 4 * f 4 12 ^ 6 - X * f 4 4 ^ 6 * f 4 6 ^ 2 * f 4 24 ^ 4 := by
    simpa only [f, map_mul, map_pow, map_sub, map_X] using
      congrArg (map (Int.castRingHom (ZMod 4))) f1_mul_f3_two_dissection
  have h4 := f_j 4 4 (by decide)
  have h6 := f_j 4 6 (by decide)
  have h8 := f_j 4 8 (by decide)
  have h12 := f_j 4 12 (by decide)
  have h24 := f_j 4 24 (by decide)
  have hc4 := f_four 4 (by decide)
  have hc12 := f_four 12 (by decide)
  simp only [E, map_mul, map_pow, map_neg, expand_f 4 2 1 two_ne_zero one_ne_zero,
    expand_f 4 2 4 two_ne_zero (by decide), expand_f 4 2 12 two_ne_zero (by decide),
    expand_j 4 2 2 two_ne_zero (by decide), expand_j 4 2 3 two_ne_zero (by decide),
    expand_j 4 2 6 two_ne_zero (by decide)]
  have h := congrArg (fun A => A * j 4 4 ^ 2 * j 4 6 ^ 2 * j 4 8 ^ 2 *
    j 4 12 ^ 2 * j 4 24 ^ 2) hd
  convert h using 1 <;> clear h hd <;> grind

private lemma E_eq : slice 0 (slice 1 (G 4)) = E := by
  rw [odd_four_dissection, slice_even]

private lemma E_coeff (n : ℕ) :
    coeff n E = (regularPartitionCount 4 9 (4 * n + 1) : ZMod 4) := by
  rw [← E_eq]
  simp only [slice, G, coeff_mk]
  congr 2
  omega

private lemma eight_mul_add_seven (n : ℕ) :
    (regularPartitionCount 4 9 (8 * n + 7) : ZMod 4) = 0 := by
  have h : slice 1 (slice 1 (G 4)) =
      expand 2 two_ne_zero (-f 4 6 ^ 2 * j 4 3 ^ 2) := by
    rw [odd_four_dissection, slice_odd]
    simp only [map_mul, map_neg, map_pow, expand_f 4 2 6 two_ne_zero (by decide),
      expand_j 4 2 3 two_ne_zero (by decide)]
  have hz := congrArg (coeff (2 * n + 1)) h
  rw [coeff_expand_of_not_dvd _ _ _ (by omega)] at hz
  simpa only [slice, G, coeff_mk, show 2 * (2 * (2 * n + 1) + 1) + 1 =
    8 * n + 7 by omega] using hz

private lemma inverse_dissection {R : Type*} [CommRing R] (A B Ai D Di x : R)
    (h4 : (4 : R) = 0) (hA : A * Ai = 1) (hD : D * Di = 1)
    (hd : D = A + 2 * x * B) : Di = Ai - 2 * x * B * Ai ^ 2 := by
  have h : D * (Ai - 2 * x * B * Ai ^ 2) = 1 := by
    rw [hd]
    calc
      (A + 2 * x * B) * (Ai - 2 * x * B * Ai ^ 2) =
          A * Ai + 2 * x * B * Ai * (1 - A * Ai) - 4 * x ^ 2 * B ^ 2 * Ai ^ 2 := by ring
      _ = 1 := by rw [hA, h4]; ring
  calc
    Di = Di * (D * (Ai - 2 * x * B * Ai ^ 2)) := by rw [h, mul_one]
    _ = (D * Di) * (Ai - 2 * x * B * Ai ^ 2) := by ring
    _ = Ai - 2 * x * B * Ai ^ 2 := by rw [hD, one_mul]

private noncomputable def H : (ZMod 4)⟦X⟧ :=
  f 4 1 ^ 3 * f 4 4 * f 4 12 * j 4 2 ^ 2 * j 4 3 * j 4 6 ^ 2

private lemma E_dissection : E = expand 2 two_ne_zero H + X * expand 2 two_ne_zero
    (-2 * f 4 4 ^ 3 * f 4 12 ^ 3 * j 4 2 ^ 3 * j 4 6 ^ 5) := by
  let A := f 4 4 ^ 4 * f 4 6 * f 4 12 ^ 2 * j 4 2 ^ 5 * j 4 8 * j 4 24
  let B := f 4 4 * f 4 6 ^ 2 * f 4 8 * f 4 24 * j 4 2 ^ 4 * j 4 12
  let Ai := f 4 2 ^ 5 * f 4 8 * f 4 24 * j 4 4 ^ 4 * j 4 6 * j 4 12 ^ 2
  have h1 := f_j 4 1 (by decide)
  have h2 := f_j 4 2 (by decide)
  have h3 := f_j 4 3 (by decide)
  have h4 := f_j 4 4 (by decide)
  have h6 := f_j 4 6 (by decide)
  have h8 := f_j 4 8 (by decide)
  have h12 := f_j 4 12 (by decide)
  have h24 := f_j 4 24 (by decide)
  have hA : A * Ai = 1 := by
    dsimp [A, Ai]
    grind
  have hD : (f 4 3 ^ 2 * j 4 1 ^ 2) * (f 4 1 ^ 2 * j 4 3 ^ 2) = 1 := by grind
  have hd : f 4 3 ^ 2 * j 4 1 ^ 2 = A + 2 * X * B := by
    have hd : f 4 3 ^ 2 * f 4 2 ^ 5 * f 4 8 * f 4 12 * f 4 24 =
        f 4 1 ^ 2 * f 4 4 ^ 4 * f 4 6 * f 4 12 ^ 3 +
          2 * X * f 4 1 ^ 2 * f 4 2 * f 4 4 * f 4 6 ^ 2 * f 4 8 ^ 2 * f 4 24 ^ 2 := by
      simpa only [f, map_mul, map_pow, map_add, map_ofNat, map_X] using
        congrArg (map (Int.castRingHom (ZMod 4))) f3_sq_div_f1_sq_two_dissection
    have h := congrArg (fun C => C * j 4 1 ^ 2 * j 4 2 ^ 5 *
      j 4 8 * j 4 12 * j 4 24) hd
    dsimp [A, B]
    convert h using 1 <;> clear h hd hA hD <;> grind
  have hc : (4 : (ZMod 4)⟦X⟧) = 0 := by
    have hc0 : (4 : ZMod 4) = 0 := ZMod.natCast_self 4
    simpa only [map_ofNat, map_zero] using
      congrArg (C : ZMod 4 →+* (ZMod 4)⟦X⟧) hc0
  have hi := inverse_dissection A B Ai (f 4 3 ^ 2 * j 4 1 ^ 2)
    (f 4 1 ^ 2 * j 4 3 ^ 2) X hc hA hD hd
  have he := congrArg (fun C => f 4 4 ^ 2 * j 4 2 ^ 2 * C) hi
  have hc2 := f_four 2 (by decide)
  simp only [E, H, map_mul, map_pow, map_neg, map_ofNat,
    expand_f 4 2 1 two_ne_zero one_ne_zero, expand_f 4 2 4 two_ne_zero (by decide),
    expand_f 4 2 12 two_ne_zero (by decide), expand_j 4 2 2 two_ne_zero (by decide),
    expand_j 4 2 3 two_ne_zero (by decide), expand_j 4 2 6 two_ne_zero (by decide)]
  dsimp [A, B, Ai] at he
  convert he using 1 <;> clear he hi hd hA hD <;> grind

private lemma sixteen_mul_add_thirteen (n : ℕ) :
    (regularPartitionCount 4 9 (16 * n + 13) : ZMod 4) = 0 := by
  have h : slice 1 E = expand 2 two_ne_zero
      (-2 * f 4 2 ^ 3 * f 4 6 ^ 3 * j 4 1 ^ 3 * j 4 3 ^ 5) := by
    rw [E_dissection, slice_odd]
    simp only [map_mul, map_pow, map_neg, map_ofNat,
      expand_f 4 2 2 two_ne_zero (by decide), expand_f 4 2 6 two_ne_zero (by decide),
      expand_j 4 2 1 two_ne_zero (by decide), expand_j 4 2 3 two_ne_zero (by decide)]
  have hz := congrArg (coeff (2 * n + 1)) h
  rw [coeff_expand_of_not_dvd _ _ _ (by omega)] at hz
  simpa only [slice, coeff_mk, E_coeff, show 4 * (2 * (2 * n + 1) + 1) + 1 =
    16 * n + 13 by omega] using hz

private lemma H_dissection : H = expand 2 two_ne_zero E +
    X * expand 2 two_ne_zero (f 4 12 ^ 2 * j 4 6 ^ 2) := by
  have hh : H = f 4 4 * f 4 12 * j 4 1 * j 4 3 * j 4 6 ^ 2 := by
    have h1 := f_j 4 1 (by decide)
    have h2 := f_j 4 2 (by decide)
    have hc1 := f_four 1 (by decide)
    dsimp [H]
    grind
  rw [hh]
  have hd : f 4 2 ^ 4 * f 4 4 * f 4 6 ^ 4 * f 4 8 ^ 2 * f 4 12 * f 4 24 ^ 2 =
      f 4 1 * f 4 3 * f 4 2 ^ 2 * f 4 8 ^ 4 * f 4 12 ^ 6 +
        X * f 4 1 * f 4 3 * f 4 4 ^ 6 * f 4 6 ^ 2 * f 4 24 ^ 4 := by
    simpa only [f, map_mul, map_pow, map_add, map_X] using
      congrArg (map (Int.castRingHom (ZMod 4))) one_div_f1_f3_two_dissection
  have h1 := f_j 4 1 (by decide)
  have h2 := f_j 4 2 (by decide)
  have h3 := f_j 4 3 (by decide)
  have h4 := f_j 4 4 (by decide)
  have h6 := f_j 4 6 (by decide)
  have h8 := f_j 4 8 (by decide)
  have h12 := f_j 4 12 (by decide)
  have h24 := f_j 4 24 (by decide)
  have hc2 := f_four 2 (by decide)
  have hc4 := f_four 4 (by decide)
  have hc6 := f_four 6 (by decide)
  have hc12 := f_four 12 (by decide)
  simp only [E, map_mul, map_pow, expand_f 4 2 1 two_ne_zero one_ne_zero,
    expand_f 4 2 4 two_ne_zero (by decide), expand_f 4 2 12 two_ne_zero (by decide),
    expand_j 4 2 2 two_ne_zero (by decide), expand_j 4 2 3 two_ne_zero (by decide),
    expand_j 4 2 6 two_ne_zero (by decide)]
  have h := congrArg (fun A => A * j 4 1 * j 4 3 * j 4 2 ^ 4 *
    j 4 6 ^ 6 * j 4 8 ^ 2 * j 4 24 ^ 2) hd
  convert h using 1 <;> clear h hd hh <;> grind

private lemma internal_mod_four (n : ℕ) :
    (regularPartitionCount 4 9 (16 * n + 1) : ZMod 4) =
      (regularPartitionCount 4 9 (4 * n + 1) : ZMod 4) := by
  have he : slice 0 E = H := by
    simpa only [slice_even] using congrArg (slice 0) E_dissection
  have hh : slice 0 H = E := by
    simpa only [slice_even] using congrArg (slice 0) H_dissection
  have h : slice 0 (slice 0 E) = E := by rw [he, hh]
  have hz := congrArg (coeff n) h
  simpa only [slice, coeff_mk, add_zero, E_coeff,
    show 4 * (2 * (2 * n)) + 1 = 16 * n + 1 by omega] using hz

private lemma thirtyTwo_mul_add_twentyFive (n : ℕ) :
    (regularPartitionCount 4 9 (32 * n + 25) : ZMod 4) = 0 := by
  have h : slice 1 (slice 0 E) = expand 2 two_ne_zero (f 4 6 ^ 2 * j 4 3 ^ 2) := by
    rw [E_dissection, slice_even, H_dissection, slice_odd]
    simp only [map_mul, map_pow, expand_f 4 2 6 two_ne_zero (by decide),
      expand_j 4 2 3 two_ne_zero (by decide)]
  have hz := congrArg (coeff (2 * n + 1)) h
  rw [coeff_expand_of_not_dvd _ _ _ (by omega)] at hz
  simpa only [slice, coeff_mk, add_zero, E_coeff,
    show 4 * (2 * (2 * (2 * n + 1) + 1)) + 1 = 32 * n + 25 by omega] using hz

private lemma family_mod_four {α : ℕ} (hα : 3 ≤ α) (n : ℕ) :
    (regularPartitionCount 4 9 (2 ^ α * n + 6 * 2 ^ (α - 3) + 1) : ZMod 4) = 0 := by
  revert hα
  induction α using Nat.strong_induction_on with
  | ind α ih =>
    intro hα
    by_cases h3 : α = 3
    · subst α
      simpa using eight_mul_add_seven n
    by_cases h4 : α = 4
    · subst α
      simpa using sixteen_mul_add_thirteen n
    by_cases h5 : α = 5
    · subst α
      simpa using thirtyTwo_mul_add_twentyFive n
    obtain ⟨β, rfl⟩ : ∃ β, α = β + 6 := ⟨α - 6, by omega⟩
    let m := 2 ^ (β + 2) * n + 3 * 2 ^ β
    have hleft : 2 ^ (β + 6) * n + 6 * 2 ^ (β + 6 - 3) + 1 = 16 * m + 1 := by
      simp only [m, show β + 6 - 3 = β + 3 by omega, pow_add]
      norm_num
      ring
    have hright : 2 ^ (β + 4) * n + 6 * 2 ^ (β + 4 - 3) + 1 = 4 * m + 1 := by
      simp only [m, show β + 4 - 3 = β + 1 by omega, pow_add]
      norm_num
      ring
    have hi := ih (β + 4) (by omega) (by omega)
    rw [hright] at hi
    rw [hleft, internal_mod_four, hi]

/-- **Congruences modulo $12$ for $b_{4,9}$ along powers of $2$.** Let $b_{4,9}(n)$ be the
number of partitions of $n$ with no part divisible by $4$ or by $9$. For all natural numbers
$\alpha \ge 3$ and $n$, $b_{4,9}(2^\alpha n + 6 \cdot 2^{\alpha - 3} + 1) \equiv 0 \pmod{12}$.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Theorem 3 (`jis-2025-25.6.1-thm-3`). -/
public theorem regularPartitionCount_four_nine_mod_twelve {α : ℕ} (hα : 3 ≤ α) (n : ℕ) :
    regularPartitionCount 4 9 (2 ^ α * n + 6 * 2 ^ (α - 3) + 1) ≡ 0 [MOD 12] := by
  have h4 : regularPartitionCount 4 9 (2 ^ α * n + 6 * 2 ^ (α - 3) + 1) ≡ 0 [MOD 4] :=
    Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp (family_mod_four hα n))
  obtain ⟨β, rfl⟩ : ∃ β, α = β + 3 := ⟨α - 3, by omega⟩
  let m := 2 ^ (β + 2) * n + 3 * 2 ^ β
  have hm : 0 < m := by
    have hp : 0 < 2 ^ β := pow_pos (by decide) β
    dsimp [m]
    omega
  have hindex : 2 ^ (β + 3) * n + 6 * 2 ^ (β + 3 - 3) + 1 = 2 * m + 1 := by
    simp only [m, Nat.add_sub_cancel, pow_add]
    norm_num
    ring
  have h3 := regular_odd_mod_three m hm
  rw [← hindex] at h3
  exact (Nat.modEq_and_modEq_iff_modEq_mul (show Nat.Coprime 3 4 by decide)).mp ⟨h3, h4⟩

end MetaMathlibExt
