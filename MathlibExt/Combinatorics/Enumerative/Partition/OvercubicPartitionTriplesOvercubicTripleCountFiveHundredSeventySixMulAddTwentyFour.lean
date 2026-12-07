/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriples
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductFourthTwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2SqDivF1Dissection
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection

/-!
# Overcubic partition triples of `576n+24` modulo eight

Two-dissections reduce the count to four times the coefficient of `q^(9n)` in `f₁^9`
modulo eight. The three-dissection of `f₂² / f₁`, reduced modulo two, identifies that
coefficient with the coefficient of `q^n` in `f₁`.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar,
*Divisibility Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80,
Theorem 6, eq. (25), case `α = 0`.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

private lemma square_dissection :
    𝔣 1 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 * 𝔣 16 ^ 2 =
      𝔣 2 * 𝔣 8 ^ 6 - 2 * X * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 16 ^ 4 := by
  have h := congrArg (expand 2 (by decide)) qEulerProduct_fourth_two_dissection
  simp only [map_mul, map_pow, map_sub, map_ofNat, expand_X,
    expand_qEulerProduct 2 1 (by decide) (by decide),
    expand_qEulerProduct 2 2 (by decide) (by decide),
    expand_qEulerProduct 2 4 (by decide) (by decide),
    expand_qEulerProduct 2 8 (by decide) (by decide)] at h
  norm_num at h
  have hu : IsUnit (𝔣 8 ^ 6 + 2 * X * 𝔣 4 ^ 2 * 𝔣 16 ^ 4) := by
    rw [isUnit_iff_constantCoeff]
    simp [constantCoeff_qEulerProduct (by decide : 1 ≤ 8),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 4),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 16)]
  apply hu.mul_left_cancel
  linear_combination -(𝔣 4 ^ 2 * 𝔣 8 * 𝔣 16 ^ 2) * one_div_f1_sq_two_dissection + 𝔣 2 * h

private noncomputable def F (p k : ℕ) : (ZMod p)⟦X⟧ :=
  map (Int.castRingHom (ZMod p)) (𝔣 k)

private noncomputable def I (p k : ℕ) : (ZMod p)⟦X⟧ := invOfUnit (F p k) 1

private lemma F_unit (p k : ℕ) (hk : 0 < k) : IsUnit (F p k) := by
  rw [isUnit_iff_constantCoeff]
  rw [← coeff_zero_eq_constantCoeff, F, coeff_map, coeff_zero_eq_constantCoeff,
    constantCoeff_qEulerProduct hk, map_one]
  exact isUnit_one

private lemma F_I (p k : ℕ) (hk : 0 < k) : F p k * I p k = 1 := by
  apply mul_invOfUnit
  rw [← coeff_zero_eq_constantCoeff, F, coeff_map, coeff_zero_eq_constantCoeff,
    constantCoeff_qEulerProduct hk, map_one]
  rfl

private lemma expand_F (p a k : ℕ) (ha : a ≠ 0) (hk : k ≠ 0) :
    expand a ha (F p k) = F p (a * k) := by
  simp only [F, ← map_expand, expand_qEulerProduct a k ha hk]

private lemma expand_I (p a k : ℕ) (ha : a ≠ 0) (hk : k ≠ 0) :
    expand a ha (I p k) = I p (a * k) := by
  apply (F_unit p (a * k)
    (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hk))).mul_left_cancel
  rw [F_I p (a * k) (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hk)),
    ← expand_F p a k ha hk, ← map_mul, F_I p k (Nat.pos_of_ne_zero hk), map_one]

private lemma F_eighth (k : ℕ) (hk : 0 < k) : F 8 k ^ 8 = F 8 (2 * k) ^ 4 := by
  ext n
  have h := qEulerProduct_iterated_primePower_congruence 2 3 k 1 1 (by decide) hk
    (by decide) (by decide) (by decide) n
  norm_num at h
  simpa only [F, ← map_pow, coeff_map, Int.coe_castRingHom, Nat.mul_comm] using
    (ZMod.intCast_eq_intCast_iff _ _ 8).2 h

private lemma F_square (k : ℕ) (hk : 0 < k) : F 2 k ^ 2 = F 2 (2 * k) := by
  ext n
  have h := qEulerProduct_iterated_primePower_congruence 2 1 k 1 1 (by decide) hk
    (by decide) (by decide) (by decide) n
  norm_num at h
  simpa only [F, ← map_pow, coeff_map, Int.coe_castRingHom, Nat.mul_comm] using
    (ZMod.intCast_eq_intCast_iff _ _ 2).2 h

private lemma cube_dissection : F 2 1 ^ 3 = F 2 3 + X * F 2 9 ^ 3 := by
  have h := congrArg (map (Int.castRingHom (ZMod 2))) f2_sq_div_f1_dissection
  simp only [map_mul, map_pow, map_add, map_X] at h
  change F 2 2 ^ 2 * F 2 3 * F 2 9 * F 2 18 =
    F 2 1 * F 2 6 * F 2 9 ^ 3 + X * F 2 1 * F 2 3 * F 2 18 ^ 3 at h
  rw [← F_square 1 (by decide), ← F_square 3 (by decide), ← F_square 9 (by decide)] at h
  apply ((F_unit 2 1 (by decide)).mul ((F_unit 2 3 (by decide)).mul
    ((F_unit 2 9 (by decide)).pow 3))).mul_left_cancel
  linear_combination h

private noncomputable def A (p : ℕ) : (ZMod p)⟦X⟧ :=
  F p 1 * F p 4 ^ 5 * I p 2 ^ 2 * I p 8 ^ 2

private noncomputable def B (p : ℕ) : (ZMod p)⟦X⟧ :=
  F p 1 * F p 8 ^ 2 * I p 4

private lemma F_dissection (p : ℕ) :
    F p 1 ^ 2 = expand 2 (by decide) (A p) - 2 * X * expand 2 (by decide) (B p) := by
  have h := congrArg (map (Int.castRingHom (ZMod p))) square_dissection
  simp only [map_mul, map_pow, map_sub, map_ofNat, map_X] at h
  change F p 1 ^ 2 * F p 4 ^ 2 * F p 8 * F p 16 ^ 2 =
    F p 2 * F p 8 ^ 6 - 2 * X * F p 2 * F p 4 ^ 2 * F p 16 ^ 4 at h
  let D := F p 4 ^ 2 * (F p 8 * F p 16 ^ 2)
  have ha : D * expand 2 (by decide) (A p) = F p 2 * F p 8 ^ 6 := by
    simp only [A, map_mul, map_pow, expand_F p 2 1 (by decide) (by decide),
      expand_F p 2 4 (by decide) (by decide), expand_I p 2 2 (by decide) (by decide),
      expand_I p 2 8 (by decide) (by decide)]
    change D * (F p 2 * F p 8 ^ 5 * I p 4 ^ 2 * I p 16 ^ 2) = _
    calc
      _ = F p 2 * F p 8 ^ 6 * (F p 4 * I p 4) ^ 2 * (F p 16 * I p 16) ^ 2 := by
        dsimp [D]
        ring
      _ = _ := by rw [F_I p 4 (by decide), F_I p 16 (by decide)]; ring
  have hb : D * (2 * X * expand 2 (by decide) (B p)) =
      2 * X * F p 2 * F p 4 ^ 2 * F p 16 ^ 4 := by
    simp only [B, map_mul, map_pow, expand_F p 2 1 (by decide) (by decide),
      expand_F p 2 8 (by decide) (by decide), expand_I p 2 4 (by decide) (by decide)]
    change D * (2 * X * (F p 2 * F p 16 ^ 2 * I p 8)) = _
    calc
      _ = 2 * X * F p 2 * F p 4 ^ 2 * F p 16 ^ 4 * (F p 8 * I p 8) := by
        dsimp [D]
        ring
      _ = _ := by rw [F_I p 8 (by decide), mul_one]
  apply (((F_unit p 4 (by decide)).pow 2).mul
    ((F_unit p 8 (by decide)).mul ((F_unit p 16 (by decide)).pow 2))).mul_left_cancel
  change D * F p 1 ^ 2 = D * _
  rw [mul_sub, ha, hb]
  linear_combination h

private lemma coeff_even (p : ℕ) (a b : (ZMod p)⟦X⟧) (n : ℕ) :
    coeff (2 * n) (expand 2 (by decide) a + X * expand 2 (by decide) b) = coeff n a := by
  rw [map_add, coeff_expand_mul]
  have hx : coeff (2 * n) (X * expand 2 (by decide) b) = 0 := by
    rw [← pow_one (X : (ZMod p)⟦X⟧), coeff_X_pow_mul']
    by_cases hn : n = 0
    · simp [hn]
    · rw [ite_eq_left (by omega), coeff_expand_of_not_dvd 2 (by decide) b (by omega)]
  rw [hx, add_zero]

private lemma coeff_odd (p : ℕ) (a b : (ZMod p)⟦X⟧) (n : ℕ) :
    coeff (2 * n + 1) (expand 2 (by decide) a + X * expand 2 (by decide) b) = coeff n b := by
  rw [map_add, coeff_expand_of_not_dvd 2 (by decide) a (by omega), zero_add,
    ← pow_one (X : (ZMod p)⟦X⟧), coeff_X_pow_mul]
  exact coeff_expand_mul _ _ _ _

private noncomputable def T (p : ℕ) : (ZMod p)⟦X⟧ :=
  map (Int.castRingHom (ZMod p)) (mk overcubicTripleCount)

private lemma T_initial : T 8 = F 8 1 ^ 2 * F 8 4 ^ 3 * I 8 2 ^ 7 := by
  have h := congrArg (map (Int.castRingHom (ZMod 8))) overcubicTripleCount_generatingFunction
  simp only [map_mul, map_pow] at h
  change F 8 1 ^ 6 * F 8 2 ^ 3 * T 8 = F 8 4 ^ 3 at h
  apply (((F_unit 8 1 (by decide)).pow 6).mul ((F_unit 8 2 (by decide)).pow 3)).mul_left_cancel
  rw [h]
  symm
  calc
    _ = F 8 1 ^ 8 * F 8 4 ^ 3 * F 8 2 ^ 3 * I 8 2 ^ 7 := by ring
    _ = F 8 4 ^ 3 * (F 8 2 * I 8 2) ^ 7 := by rw [F_eighth 1 (by decide)]; ring
    _ = _ := by rw [F_I 8 2 (by decide)]; ring

private noncomputable def C₁ (p : ℕ) : (ZMod p)⟦X⟧ :=
  F p 4 ^ 5 * I p 1 ^ 5 * I p 8 ^ 2

private noncomputable def C₂ (p : ℕ) : (ZMod p)⟦X⟧ :=
  F p 2 ^ 2 * F p 8 ^ 2 * I p 1 ^ 5 * I p 4

private lemma I_dissection (p : ℕ) :
    I p 1 ^ 2 = expand 2 (by decide) (C₁ p) + 2 * X * expand 2 (by decide) (C₂ p) := by
  have h := congrArg (map (Int.castRingHom (ZMod p))) one_div_f1_sq_two_dissection
  simp only [map_mul, map_pow, map_add, map_ofNat, map_X] at h
  change F p 2 ^ 5 * F p 8 * F p 16 ^ 2 =
    F p 1 ^ 2 * F p 8 ^ 6 + 2 * X * F p 1 ^ 2 * F p 4 ^ 2 * F p 16 ^ 4 at h
  let D := F p 2 ^ 5 * (F p 8 * F p 16 ^ 2)
  have ha : D * expand 2 (by decide) (C₁ p) = F p 8 ^ 6 := by
    simp only [C₁, map_mul, map_pow, expand_F p 2 4 (by decide) (by decide),
      expand_I p 2 1 (by decide) (by decide), expand_I p 2 8 (by decide) (by decide)]
    change D * (F p 8 ^ 5 * I p 2 ^ 5 * I p 16 ^ 2) = _
    calc
      _ = F p 8 ^ 6 * (F p 2 * I p 2) ^ 5 * (F p 16 * I p 16) ^ 2 := by dsimp [D]; ring
      _ = _ := by rw [F_I p 2 (by decide), F_I p 16 (by decide)]; ring
  have hb : D * (2 * X * expand 2 (by decide) (C₂ p)) =
      2 * X * F p 4 ^ 2 * F p 16 ^ 4 := by
    simp only [C₂, map_mul, map_pow, expand_F p 2 2 (by decide) (by decide),
      expand_F p 2 8 (by decide) (by decide), expand_I p 2 1 (by decide) (by decide),
      expand_I p 2 4 (by decide) (by decide)]
    change D * (2 * X * (F p 4 ^ 2 * F p 16 ^ 2 * I p 2 ^ 5 * I p 8)) = _
    calc
      _ = 2 * X * F p 4 ^ 2 * F p 16 ^ 4 * (F p 2 * I p 2) ^ 5 * (F p 8 * I p 8) := by
        dsimp [D]
        ring
      _ = _ := by rw [F_I p 2 (by decide), F_I p 8 (by decide)]; ring
  apply (((F_unit p 2 (by decide)).pow 5).mul
    ((F_unit p 8 (by decide)).mul ((F_unit p 16 (by decide)).pow 2))).mul_left_cancel
  change D * I p 1 ^ 2 = D * _
  rw [mul_add, ha, hb]
  calc
    _ = (F p 1 ^ 2 * F p 8 ^ 6 + 2 * X * F p 1 ^ 2 * F p 4 ^ 2 * F p 16 ^ 4) * I p 1 ^ 2 := by
      rw [← h]
      dsimp [D]
      ring
    _ = (F p 1 * I p 1) ^ 2 * (F p 8 ^ 6 + 2 * X * F p 4 ^ 2 * F p 16 ^ 4) := by ring
    _ = _ := by rw [F_I p 1 (by decide)]; ring

private lemma F_even_mul (p : ℕ) (H : (ZMod p)⟦X⟧) (n : ℕ) :
    coeff (2 * n) (F p 1 ^ 2 * expand 2 (by decide) H) = coeff n (A p * H) := by
  have h : F p 1 ^ 2 * expand 2 (by decide) H =
      expand 2 (by decide) (A p * H) + X * expand 2 (by decide) (-2 * B p * H) := by
    rw [F_dissection]
    simp only [map_mul, map_neg, map_ofNat]
    ring
  rw [h, coeff_even]

private lemma I_even_mul (p : ℕ) (H : (ZMod p)⟦X⟧) (n : ℕ) :
    coeff (2 * n) (I p 1 ^ 2 * expand 2 (by decide) H) = coeff n (C₁ p * H) := by
  have h : I p 1 ^ 2 * expand 2 (by decide) H =
      expand 2 (by decide) (C₁ p * H) + X * expand 2 (by decide) (2 * C₂ p * H) := by
    rw [I_dissection]
    simp only [map_mul, map_ofNat]
    ring
  rw [h, coeff_even]

private lemma I_odd_mul (p : ℕ) (H : (ZMod p)⟦X⟧) (n : ℕ) :
    coeff (2 * n + 1) (I p 1 ^ 2 * expand 2 (by decide) H) = 2 * coeff n (C₂ p * H) := by
  have h : I p 1 ^ 2 * expand 2 (by decide) H =
      expand 2 (by decide) (C₁ p * H) + X * expand 2 (by decide) (2 * (C₂ p * H)) := by
    rw [I_dissection]
    simp only [map_mul, map_ofNat]
    ring
  rw [h, coeff_odd]
  exact coeff_ofNat_mul

private lemma coeff_shift_expand_zero (p d r n : ℕ) (hd : d ≠ 0) (a : (ZMod p)⟦X⟧)
    (h : r ≤ n → ¬ d ∣ n - r) : coeff n (X ^ r * expand d hd a) = 0 := by
  rw [coeff_X_pow_mul']
  split_ifs with hr
  · exact coeff_expand_of_not_dvd d hd a (h hr)
  · rfl

private lemma nine_coeff (n : ℕ) : coeff (9 * n) (F 2 1 ^ 9) = coeff n (F 2 1) := by
  have htwo : (2 : (ZMod 2)⟦X⟧) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C (R := ZMod 2))
      (show (2 : ZMod 2) = 0 by decide)
  have hc : F 2 1 ^ 9 = F 2 3 ^ 3 + X * (F 2 3 ^ 2 * F 2 9 ^ 3) +
      X ^ 2 * (F 2 3 * F 2 9 ^ 6) + X ^ 3 * F 2 9 ^ 9 := by
    rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, cube_dissection]
    linear_combination (X * F 2 3 ^ 2 * F 2 9 ^ 3 + X ^ 2 * F 2 3 * F 2 9 ^ 6) * htwo
  have ha : F 2 3 ^ 3 = expand 3 (by decide) (F 2 1 ^ 3) := by
    simp only [map_pow, expand_F 2 3 1 (by decide) (by decide)]
  have hb : F 2 3 ^ 2 * F 2 9 ^ 3 = expand 3 (by decide) (F 2 1 ^ 2 * F 2 3 ^ 3) := by
    simp only [map_mul, map_pow, expand_F 2 3 1 (by decide) (by decide),
      expand_F 2 3 3 (by decide) (by decide)]
  have hd : F 2 3 * F 2 9 ^ 6 = expand 3 (by decide) (F 2 1 * F 2 3 ^ 6) := by
    simp only [map_mul, map_pow, expand_F 2 3 1 (by decide) (by decide),
      expand_F 2 3 3 (by decide) (by decide)]
  have he : F 2 9 ^ 9 = expand 9 (by decide) (F 2 1 ^ 9) := by
    simp only [map_pow, expand_F 2 9 1 (by decide) (by decide)]
  rw [hc, ha, hb, hd, he, map_add, map_add, map_add]
  have hz₁ := coeff_shift_expand_zero 2 3 1 (9 * n) (by decide)
    (F 2 1 ^ 2 * F 2 3 ^ 3) (by omega)
  have hz₂ := coeff_shift_expand_zero 2 3 2 (9 * n) (by decide)
    (F 2 1 * F 2 3 ^ 6) (by omega)
  have hz₃ := coeff_shift_expand_zero 2 9 3 (9 * n) (by decide)
    (F 2 1 ^ 9) (by omega)
  rw [pow_one] at hz₁
  rw [hz₁, hz₂, hz₃, add_zero, add_zero, add_zero,
    show 9 * n = 3 * (3 * n) by omega, coeff_expand_mul, cube_dissection, map_add]
  have hf : F 2 3 = expand 3 (by decide) (F 2 1) := (expand_F 2 3 1 (by decide) (by decide)).symm
  have hg : F 2 9 ^ 3 = expand 9 (by decide) (F 2 1 ^ 3) := by
    simp only [map_pow, expand_F 2 9 1 (by decide) (by decide)]
  rw [hf, hg, coeff_expand_mul, ← pow_one (X : (ZMod 2)⟦X⟧),
    coeff_shift_expand_zero 2 9 1 (3 * n) (by decide) (F 2 1 ^ 3) (by omega), add_zero]

private lemma four_power (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    4 * F 8 k ^ (2 * m) = 4 * F 8 (2 * k) ^ m := by
  ext n
  have h := qEulerProduct_iterated_primePower_congruence 2 1 k 1 m (by decide) hk
    (by decide) hm (by decide) n
  norm_num at h
  have h₄ : 4 * coeff n (𝔣 k ^ (2 * m)) ≡ 4 * coeff n (𝔣 (2 * k) ^ m) [ZMOD 8] := by
    simpa only [Nat.mul_comm, show (4 : ℤ) * 2 = 8 by decide] using h.mul_left' (c := 4)
  simpa only [F, coeff_ofNat_mul, ← map_pow, coeff_map, Int.coe_castRingHom,
    Int.cast_mul, Int.cast_ofNat] using (ZMod.intCast_eq_intCast_iff _ _ 8).2 h₄

private lemma four_nine_coeff (n : ℕ) :
    4 * coeff (9 * n) (F 8 1 ^ 9) = 4 * coeff n (F 8 1) := by
  have h : coeff (9 * n) (𝔣 1 ^ 9) ≡ coeff n (𝔣 1) [ZMOD 2] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    simpa only [F, ← map_pow, coeff_map, Int.coe_castRingHom] using nine_coeff n
  have h₄ : 4 * coeff (9 * n) (𝔣 1 ^ 9) ≡ 4 * coeff n (𝔣 1) [ZMOD 8] := by
    simpa only [show (4 : ℤ) * 2 = 8 by decide] using h.mul_left' (c := 4)
  simpa only [F, ← map_pow, coeff_map, Int.coe_castRingHom, Int.cast_mul, Int.cast_ofNat] using
    (ZMod.intCast_eq_intCast_iff _ _ 8).2 h₄

private noncomputable def S₁ : (ZMod 8)⟦X⟧ :=
  F 8 2 * F 8 4 ^ 5 * I 8 1 ^ 6 * I 8 8 ^ 2

private noncomputable def S₂ : (ZMod 8)⟦X⟧ :=
  F 8 1 ^ 2 * F 8 4 ^ 5 * I 8 2 ^ 3 * I 8 8 ^ 2

private noncomputable def R : (ZMod 8)⟦X⟧ :=
  F 8 2 ^ 3 * F 8 4 ^ 3 * I 8 1 ^ 2 * I 8 8 ^ 2

private noncomputable def G : (ZMod 8)⟦X⟧ :=
  F 8 2 ^ 5 * F 8 8 ^ 2 * I 8 1 ^ 2 * I 8 4 ^ 3

private noncomputable def L : (ZMod 8)⟦X⟧ := F 8 4 * F 8 8 ^ 2 * I 8 2

private noncomputable def M : (ZMod 8)⟦X⟧ := F 8 2 * F 8 4 ^ 2 * I 8 1

private lemma T_even (n : ℕ) : coeff (2 * n) (T 8) = coeff n S₁ := by
  have he : F 8 4 ^ 3 * I 8 2 ^ 7 = expand 2 (by decide) (F 8 2 ^ 3 * I 8 1 ^ 7) := by
    simp only [map_mul, map_pow, expand_F 8 2 2 (by decide) (by decide),
      expand_I 8 2 1 (by decide) (by decide)]
  rw [T_initial, show F 8 1 ^ 2 * F 8 4 ^ 3 * I 8 2 ^ 7 =
    F 8 1 ^ 2 * (F 8 4 ^ 3 * I 8 2 ^ 7) by ring, he, F_even_mul]
  congr 1
  calc
    A 8 * (F 8 2 ^ 3 * I 8 1 ^ 7) = S₁ * (F 8 1 * I 8 1) * (F 8 2 * I 8 2) ^ 2 := by
      dsimp [A, S₁]
      ring
    _ = S₁ := by rw [F_I 8 1 (by decide), F_I 8 2 (by decide)]; ring

private lemma S₁_eq_S₂ : S₁ = S₂ := by
  apply (((F_unit 8 1 (by decide)).pow 6).mul ((F_unit 8 2 (by decide)).pow 3)).mul_left_cancel
  have h₁ : (F 8 1 ^ 6 * F 8 2 ^ 3) * S₁ = F 8 2 ^ 4 * F 8 4 ^ 5 * I 8 8 ^ 2 := by
    calc
      _ = F 8 2 ^ 4 * F 8 4 ^ 5 * I 8 8 ^ 2 * (F 8 1 * I 8 1) ^ 6 := by dsimp [S₁]; ring
      _ = _ := by rw [F_I 8 1 (by decide)]; ring
  have h₂ : (F 8 1 ^ 6 * F 8 2 ^ 3) * S₂ = F 8 2 ^ 4 * F 8 4 ^ 5 * I 8 8 ^ 2 := by
    calc
      _ = F 8 1 ^ 8 * F 8 4 ^ 5 * I 8 8 ^ 2 * (F 8 2 * I 8 2) ^ 3 := by dsimp [S₂]; ring
      _ = _ := by rw [F_eighth 1 (by decide), F_I 8 2 (by decide)]; ring
  exact h₁.trans h₂.symm

private lemma T_four (n : ℕ) : coeff (4 * n) (T 8) = coeff n R := by
  have he : F 8 4 ^ 5 * I 8 2 ^ 3 * I 8 8 ^ 2 =
      expand 2 (by decide) (F 8 2 ^ 5 * I 8 1 ^ 3 * I 8 4 ^ 2) := by
    simp only [map_mul, map_pow, expand_F 8 2 2 (by decide) (by decide),
      expand_I 8 2 1 (by decide) (by decide), expand_I 8 2 4 (by decide) (by decide)]
  rw [show 4 * n = 2 * (2 * n) by omega, T_even, S₁_eq_S₂, S₂,
    show F 8 1 ^ 2 * F 8 4 ^ 5 * I 8 2 ^ 3 * I 8 8 ^ 2 =
      F 8 1 ^ 2 * (F 8 4 ^ 5 * I 8 2 ^ 3 * I 8 8 ^ 2) by ring, he, F_even_mul]
  congr 1
  calc
    _ = R * (F 8 1 * I 8 1) * (F 8 2 * I 8 2) ^ 2 * (F 8 4 * I 8 4) ^ 2 := by dsimp [A, R]; ring
    _ = R := by rw [F_I 8 1 (by decide), F_I 8 2 (by decide), F_I 8 4 (by decide)]; ring

private lemma R_expand :
    R = I 8 1 ^ 2 * expand 2 (by decide) (F 8 1 ^ 3 * F 8 2 ^ 3 * I 8 4 ^ 2) := by
  simp only [map_mul, map_pow, expand_F 8 2 1 (by decide) (by decide),
    expand_F 8 2 2 (by decide) (by decide), expand_I 8 2 4 (by decide) (by decide)]
  dsimp [R]
  ring

private lemma R_even (n : ℕ) : coeff (2 * n) R = coeff n R := by
  conv_lhs => rw [R_expand, I_even_mul]
  apply congrArg (coeff n)
  calc
    _ = R * (F 8 1 * I 8 1) ^ 3 * (F 8 4 * I 8 4) ^ 2 := by dsimp [C₁, R]; ring
    _ = R := by rw [F_I 8 1 (by decide), F_I 8 4 (by decide)]; ring

private lemma R_odd (n : ℕ) : coeff (2 * n + 1) R = 2 * coeff n G := by
  rw [R_expand, I_odd_mul]
  apply congrArg (fun s : (ZMod 8)⟦X⟧ => 2 * coeff n s)
  calc
    _ = G * (F 8 1 * I 8 1) ^ 3 := by dsimp [C₂, G]; ring
    _ = G := by rw [F_I 8 1 (by decide)]; ring

private lemma G_odd (n : ℕ) : coeff (2 * n + 1) G = 2 * coeff n L := by
  have he : G = I 8 1 ^ 2 * expand 2 (by decide) (F 8 1 ^ 5 * F 8 4 ^ 2 * I 8 2 ^ 3) := by
    simp only [map_mul, map_pow, expand_F 8 2 1 (by decide) (by decide),
      expand_F 8 2 4 (by decide) (by decide), expand_I 8 2 2 (by decide) (by decide)]
    dsimp [G]
    ring
  rw [he, I_odd_mul]
  apply congrArg (fun s : (ZMod 8)⟦X⟧ => 2 * coeff n s)
  calc
    _ = L * (F 8 1 * I 8 1) ^ 5 * (F 8 2 * I 8 2) ^ 2 * (F 8 4 * I 8 4) := by dsimp [C₂, L]; ring
    _ = L := by rw [F_I 8 1 (by decide), F_I 8 2 (by decide), F_I 8 4 (by decide)]; ring

private lemma T_eight (n : ℕ) : coeff (8 * n) (T 8) = coeff n R := by
  rw [show 8 * n = 4 * (2 * n) by omega, T_four, R_even]

private lemma L_expand : L = expand 2 (by decide) M := by
  simp only [M, map_mul, map_pow, expand_F 8 2 2 (by decide) (by decide),
    expand_F 8 2 4 (by decide) (by decide), expand_I 8 2 1 (by decide) (by decide)]
  rfl

private lemma four_M : 4 * M = 4 * F 8 1 ^ 9 := by
  have h₂ : 4 * F 8 2 ^ 2 = 4 * F 8 4 := by
    simpa only [pow_one] using four_power 2 1 (by decide) (by decide)
  have h₂' : 4 * F 8 2 ^ 4 = 4 * F 8 4 ^ 2 := by
    linear_combination (F 8 2 ^ 2 + F 8 4) * h₂
  have h₁ : 4 * F 8 1 ^ 10 = 4 * F 8 2 ^ 5 := four_power 1 5 (by decide) (by decide)
  apply (F_unit 8 1 (by decide)).mul_left_cancel
  calc
    _ = 4 * F 8 2 * F 8 4 ^ 2 * (F 8 1 * I 8 1) := by dsimp [M]; ring
    _ = F 8 2 * (4 * F 8 4 ^ 2) := by rw [F_I 8 1 (by decide)]; ring
    _ = F 8 2 * (4 * F 8 2 ^ 4) := by rw [h₂']
    _ = 4 * F 8 2 ^ 5 := by ring
    _ = 4 * F 8 1 ^ 10 := h₁.symm
    _ = _ := by ring

private lemma target_coeff (n : ℕ) : coeff (576 * n + 24) (T 8) = 4 * coeff n (F 8 1) := by
  rw [show 576 * n + 24 = 8 * (72 * n + 3) by omega, T_eight,
    show 72 * n + 3 = 2 * (36 * n + 1) + 1 by omega, R_odd,
    show 36 * n + 1 = 2 * (18 * n) + 1 by omega, G_odd,
    L_expand, show 18 * n = 2 * (9 * n) by omega, coeff_expand_mul]
  have hm := congrArg (coeff (9 * n)) four_M
  simp only [coeff_ofNat_mul] at hm
  calc
    2 * (2 * coeff (9 * n) M) = 4 * coeff (9 * n) M := by ring
    _ = 4 * coeff (9 * n) (F 8 1 ^ 9) := hm
    _ = _ := four_nine_coeff n

/-- **Overcubic partition triples of $576n+24$ modulo 8.** Let $\mathrm{bt}(n)$ be the number of
overcubic partition triples of $n$, and let $f_1 = \prod_{m \ge 1} (1 - q^m)$. For every natural
number $n$, $\mathrm{bt}(576n+24) \equiv 4 c_n \pmod 8$, where $c_n$ is the coefficient of $q^n$
in $f_1$; that is, $\sum_{n \ge 0} \mathrm{bt}(576n+24) q^n \equiv 4 f_1 \pmod 8$.

This is the $\alpha = 0$ case of the paper's statement.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Theorem 6,
eq. (25), case `α = 0` (`integers-2024-A80-thm-6`). -/
public theorem overcubicTripleCount_fiveHundredSeventySix_mul_add_twentyFour (n : ℕ) :
    overcubicTripleCount (576 * n + 24) ≡ 4 * coeff n (𝔣 1) [ZMOD 8]
    := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
  simpa only [T, F, coeff_map, coeff_mk, Int.coe_castRingHom, Int.cast_mul, Int.cast_ofNat] using
    target_coeff n

end

end MetaMathlibExt
