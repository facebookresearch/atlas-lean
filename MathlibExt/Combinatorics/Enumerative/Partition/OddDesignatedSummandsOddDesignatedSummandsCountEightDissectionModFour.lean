/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection

/-!
# Eight-dissection of odd designated-summand counts modulo four

Reducing the two-dissection of `f₁ * f₃` modulo four and cubing it separates the even
coefficients of the counting series. Applying the same dissection again separates the
coefficients at `8n` and `8n + 4`.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for
2-Regular Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Corollary 3.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

namespace oddDesignatedSummandsCount_eight_dissection_mod_four

local notation "S" => (ZMod 4)⟦X⟧
local notation "F" k:arg => PowerSeries.map (Int.castRingHom (ZMod 4)) (qEulerProduct k)

private lemma F_pow_four (k : ℕ) (hk : 0 < k) : F k ^ 4 = F (2 * k) ^ 2 := by
  ext n
  simp only [← map_pow, coeff_map, Int.coe_castRingHom]
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mpr
  simpa [Nat.mul_comm] using qEulerProduct_iterated_primePower_congruence 2 2 k 1 1
    Nat.prime_two hk (by decide) (by decide) (by decide) n

private lemma isUnit_F (k : ℕ) (hk : 0 < k) : IsUnit (F k) := by
  apply IsUnit.map (PowerSeries.map (Int.castRingHom (ZMod 4)))
  rw [isUnit_iff_constantCoeff, constantCoeff_qEulerProduct hk]
  exact isUnit_one

private lemma expand_F (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    expand a ha (F b) = F (a * b) := by
  rw [← map_expand, qEulerProduct_eq_expand b hb, ← expand_mul]
  rw [← qEulerProduct_eq_expand (a * b) (Nat.mul_ne_zero ha hb)]

private lemma simple_dissection :
    F 1 * F 3 * F 2 * F 6 = F 2 ^ 2 * F 4 ^ 2 - X * F 6 ^ 2 * F 12 ^ 2 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 4))) f1_mul_f3_two_dissection
  simp only [map_mul, map_pow, map_sub, map_X] at h
  apply (((((isUnit_F 4 (by decide)).pow 2).mul ((isUnit_F 8 (by decide)).pow 2)).mul
    ((isUnit_F 12 (by decide)).pow 2)).mul ((isUnit_F 24 (by decide)).pow 2)).mul_right_cancel
  calc
    _ = F 1 * F 3 * F 2 * F 4 ^ 2 * F 6 * F 8 ^ 2 * F 12 ^ 2 * F 24 ^ 2 := by ring
    _ = F 2 ^ 2 * F 8 ^ 4 * F 12 ^ 6 - X * F 4 ^ 6 * F 6 ^ 2 * F 24 ^ 4 := h
    _ = _ := by
      symm
      calc
        _ = F 2 ^ 2 * F 4 ^ 4 * F 8 ^ 2 * F 12 ^ 2 * F 24 ^ 2 -
            X * F 4 ^ 2 * F 6 ^ 2 * F 8 ^ 2 * F 12 ^ 4 * F 24 ^ 2 := by ring
        _ = _ := by
          rw [F_pow_four 4 (by decide), F_pow_four 12 (by decide)]
          conv_rhs => rw [show F 12 ^ 6 = F 12 ^ 2 * F 12 ^ 4 by ring,
            show F 4 ^ 6 = F 4 ^ 2 * F 4 ^ 4 by ring]
          rw [F_pow_four 4 (by decide), F_pow_four 12 (by decide)]
          ring

private noncomputable abbrev V : S := F 1 ^ 6 * invOfUnit (F 3 ^ 2) 1
private noncomputable abbrev A : S := F 1 ^ 2 * F 2 ^ 2
private noncomputable abbrev B : S := F 3 ^ 2 * F 6 ^ 2
private noncomputable abbrev D : S := F 1 ^ 5 * F 3 ^ 3 * F 6
private noncomputable abbrev E : S :=
  expand 4 (by decide) V + 2 * X * F 2 ^ 2 * F 4 ^ 2 * F 6 ^ 2 + X ^ 2 * F 24 ^ 2
private noncomputable abbrev J : S :=
  F 2 * (-3 * A ^ 2 * B - X * B ^ 3) * invOfUnit D 1

private lemma V_mul : V * F 3 ^ 2 = F 1 ^ 6 := by
  rw [V, mul_assoc, invOfUnit_mul _ _ (by
    rw [map_pow]
    change (↑(constantCoeff (qEulerProduct 3)) : ZMod 4) ^ 2 = 1
    rw [constantCoeff_qEulerProduct (by decide), Int.cast_one, one_pow]), mul_one]

private lemma E_mul : E * D = F 2 * (A ^ 3 + 3 * X * A * B ^ 2) := by
  have h1 := F_pow_four 1 (by decide)
  have h2 := F_pow_four 2 (by decide)
  have h3 := F_pow_four 3 (by decide)
  have h6 := F_pow_four 6 (by decide)
  have h12 := F_pow_four 12 (by decide)
  have h16 : F 1 ^ 6 = F 1 ^ 2 * F 2 ^ 2 := by
    rw [show F 1 ^ 6 = F 1 ^ 2 * F 1 ^ 4 by ring, h1]
  have hn : F 2 * (A ^ 3 + 3 * X * A * B ^ 2) =
      F 1 ^ 5 * (F 1 * F 2 * (F 2 ^ 6 + 3 * X * F 6 ^ 6)) := by
    calc
      _ = F 1 ^ 6 * F 2 ^ 7 + 3 * X * F 1 ^ 2 * F 2 ^ 3 * F 3 ^ 4 * F 6 ^ 4 := by
        dsimp [A, B]; ring
      _ = F 1 ^ 6 * F 2 ^ 7 + 3 * X * F 1 ^ 6 * F 2 * F 6 ^ 6 := by rw [h3, h16]; ring
      _ = _ := by ring
  have hv : expand 4 (by decide) V * F 12 ^ 2 = F 4 ^ 6 := by
    calc
      _ = expand 4 (by decide) (V * F 3 ^ 2) := by
        conv_rhs => rw [map_mul, map_pow, expand_F 4 3 (by decide) (by decide)]
      _ = expand 4 (by decide) (F 1 ^ 6) := by rw [V_mul]
      _ = _ := by rw [map_pow, expand_F 4 1 (by decide) (by decide)]
  have hc : (-3 : S) = 1 := by
    have h : (4 : S) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (C : ZMod 4 →+* S) (show (4 : ZMod 4) = 0 by decide)
    linear_combination -h
  have hb8 : F 2 ^ 8 = F 4 ^ 4 := by
    rw [show F 2 ^ 8 = (F 2 ^ 4) ^ 2 by ring, h2]; ring
  have hb6 : F 2 ^ 6 = F 2 ^ 2 * F 4 ^ 2 := by
    rw [show F 2 ^ 6 = F 2 ^ 2 * F 2 ^ 4 by ring, h2]
  have he6 : F 6 ^ 6 = F 6 ^ 2 * F 12 ^ 2 := by
    rw [show F 6 ^ 6 = F 6 ^ 2 * F 6 ^ 4 by ring, h6]
  have he8 : F 6 ^ 8 = F 12 ^ 4 := by
    rw [show F 6 ^ 8 = (F 6 ^ 4) ^ 2 by ring, h6]; ring
  have he : F 1 * F 2 * F 6 ^ 3 =
      F 3 ^ 3 * (F 2 ^ 2 * F 4 ^ 2 - X * F 6 ^ 2 * F 12 ^ 2) := by
    linear_combination F 3 ^ 3 * simple_dissection - F 1 * F 2 * F 6 * h3
  have hp : (F 2 ^ 2 * F 4 ^ 2 - X * F 6 ^ 2 * F 12 ^ 2) *
      (F 2 ^ 6 + 3 * X * F 6 ^ 6) =
      F 4 ^ 6 + 2 * X * F 2 ^ 2 * F 4 ^ 2 * F 6 ^ 2 * F 12 ^ 2 -
        3 * X ^ 2 * F 12 ^ 6 := by
    calc
      _ = F 2 ^ 8 * F 4 ^ 2 + 3 * X * F 2 ^ 2 * F 4 ^ 2 * F 6 ^ 6 -
          X * F 2 ^ 6 * F 6 ^ 2 * F 12 ^ 2 - 3 * X ^ 2 * F 6 ^ 8 * F 12 ^ 2 := by ring
      _ = _ := by rw [hb8, hb6, he6, he8]; ring
  have halg : F 1 * F 2 * (F 2 ^ 6 + 3 * X * F 6 ^ 6) * F 12 ^ 2 =
      F 3 ^ 3 * F 6 * (F 4 ^ 6 + 2 * X * F 2 ^ 2 * F 4 ^ 2 * F 6 ^ 2 * F 12 ^ 2 -
        3 * X ^ 2 * F 12 ^ 6) := by
    calc
      _ = F 6 * (F 1 * F 2 * F 6 ^ 3) * (F 2 ^ 6 + 3 * X * F 6 ^ 6) := by
        rw [← h6]; ring
      _ = F 6 * F 3 ^ 3 * ((F 2 ^ 2 * F 4 ^ 2 - X * F 6 ^ 2 * F 12 ^ 2) *
          (F 2 ^ 6 + 3 * X * F 6 ^ 6)) := by rw [he]; ring
      _ = _ := by rw [hp]; ring
  apply ((isUnit_F 12 (by decide)).pow 2).mul_right_cancel
  calc
    E * D * F 12 ^ 2 =
        (F 4 ^ 6 + 2 * X * F 2 ^ 2 * F 4 ^ 2 * F 6 ^ 2 * F 12 ^ 2 +
          X ^ 2 * F 24 ^ 2 * F 12 ^ 2) * D := by
      dsimp [E]
      linear_combination D * hv
    _ = (F 4 ^ 6 + 2 * X * F 2 ^ 2 * F 4 ^ 2 * F 6 ^ 2 * F 12 ^ 2 -
          3 * X ^ 2 * F 12 ^ 6) * D := by
      rw [← h12]
      linear_combination -X ^ 2 * F 12 ^ 6 * D * hc
    _ = F 1 ^ 5 * (F 1 * F 2 * (F 2 ^ 6 + 3 * X * F 6 ^ 6)) * F 12 ^ 2 := by
      dsimp [D]
      linear_combination -F 1 ^ 5 * halg
    _ = _ := by rw [← hn]

private lemma series_dissection :
    PowerSeries.map (Int.castRingHom (ZMod 4)) oddDesignatedSummandsSeries =
    expand 2 two_ne_zero E + X * expand 2 two_ne_zero J := by
  let P := PowerSeries.map (Int.castRingHom (ZMod 4)) oddDesignatedSummandsSeries
  have hg : F 1 * F 3 * F 12 * P = F 4 * F 6 ^ 2 := by
    have hm : PowerSeries.mk oddDesignatedSummandsCount = oddDesignatedSummandsSeries := by
      ext n
      simp [oddDesignatedSummandsCount]
    simpa only [hm, map_mul, map_pow] using
      congrArg (PowerSeries.map (Int.castRingHom (ZMod 4)))
        oddDesignatedSummandsCount_generatingFunction
  have hs : P * (F 2 ^ 2 * F 12) = F 4 * (F 1 * F 3) ^ 3 := by
    apply ((isUnit_F 6 (by decide)).pow 2).mul_right_cancel
    calc
      _ = F 1 ^ 4 * F 12 * P * F 3 ^ 4 := by
        rw [F_pow_four 1 (by decide), F_pow_four 3 (by decide)]; ring
      _ = (F 1 * F 3 * F 12 * P) * (F 1 * F 3) ^ 3 := by ring
      _ = _ := by rw [hg]; ring
  have hd : IsUnit D :=
    (((isUnit_F 1 (by decide)).pow 5).mul ((isUnit_F 3 (by decide)).pow 3)).mul
      (isUnit_F 6 (by decide))
  have hj : J * D = F 2 * (-3 * A ^ 2 * B - X * B ^ 3) := by
    rw [J, mul_assoc, invOfUnit_mul _ _ (by
      simp only [D, map_mul, map_pow]
      change (↑(constantCoeff (qEulerProduct 1)) : ZMod 4) ^ 5 *
        (↑(constantCoeff (qEulerProduct 3)) : ZMod 4) ^ 3 *
        (↑(constantCoeff (qEulerProduct 6)) : ZMod 4) = 1
      rw [constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
        constantCoeff_qEulerProduct (by decide : 1 ≤ 3),
        constantCoeff_qEulerProduct (by decide : 1 ≤ 6), Int.cast_one, one_pow,
        one_pow, mul_one, mul_one]), mul_one]
  have he : expand 2 two_ne_zero E * expand 2 two_ne_zero D =
      F 4 * (expand 2 two_ne_zero A ^ 3 +
        3 * X ^ 2 * expand 2 two_ne_zero A * expand 2 two_ne_zero B ^ 2) := by
    simpa only [map_mul, map_add, map_pow, map_ofNat, expand_X,
      expand_F 2 2 two_ne_zero two_ne_zero] using
      congrArg (expand 2 two_ne_zero) E_mul
  have hjm : expand 2 two_ne_zero J * expand 2 two_ne_zero D =
      F 4 * (-3 * expand 2 two_ne_zero A ^ 2 * expand 2 two_ne_zero B -
        X ^ 2 * expand 2 two_ne_zero B ^ 3) := by
    simpa only [map_mul, map_sub, map_neg, map_pow, map_ofNat, expand_X,
      expand_F 2 2 two_ne_zero two_ne_zero] using
      congrArg (expand 2 two_ne_zero) hj
  have hab : F 1 * F 3 * (F 2 * F 6) =
      expand 2 two_ne_zero A - X * expand 2 two_ne_zero B := by
    simpa only [A, B, map_mul, map_pow, expand_F 2 1 two_ne_zero one_ne_zero,
      expand_F 2 2 two_ne_zero two_ne_zero, expand_F 2 3 two_ne_zero (by decide),
      expand_F 2 6 two_ne_zero (by decide), mul_assoc] using simple_dissection
  apply (hd.map (expand 2 two_ne_zero)).mul_right_cancel
  change P * expand 2 two_ne_zero D = _
  calc
    _ = P * (F 2 ^ 2 * F 12) * (F 2 * F 6) ^ 3 := by
      simp only [D, map_mul, map_pow, expand_F 2 1 two_ne_zero one_ne_zero,
        expand_F 2 3 two_ne_zero (by decide), expand_F 2 6 two_ne_zero (by decide)]
      ring
    _ = F 4 * (expand 2 two_ne_zero A - X * expand 2 two_ne_zero B) ^ 3 := by
      rw [hs, mul_assoc, ← mul_pow, hab]
    _ = _ := by linear_combination -he - X * hjm

private lemma shifted_coeff_zero (a b m : ℕ) (ha : a ≠ 0) (p : S)
    (h : ∀ k : ℕ, m ≠ a * k + b) : coeff m (X ^ b * expand a ha p) = 0 := by
  rw [coeff_X_pow_mul']
  split_ifs with hb
  · apply coeff_expand_of_not_dvd
    rintro ⟨k, hk⟩
    exact h k (by omega)
  · rfl

private lemma even_coeff (m : ℕ) :
    coeff (2 * m) (PowerSeries.map (Int.castRingHom (ZMod 4)) oddDesignatedSummandsSeries) =
      coeff m E := by
  have ho : coeff (2 * m) (X * expand 2 two_ne_zero J) = 0 := by
    simpa only [pow_one] using shifted_coeff_zero 2 1 (2 * m) two_ne_zero J (by omega)
  simpa only [map_add, coeff_expand_mul, ho, add_zero] using
    congrArg (coeff (2 * m)) series_dissection

private lemma E_coeff (n : ℕ) : coeff (4 * n) E = coeff n V ∧
    coeff (4 * n + 2) E = coeff n (F 6 ^ 2) := by
  let T : S := 2 * (F 1 ^ 2 * F 2 ^ 2 * F 3 ^ 2)
  have ht : 2 * X * F 2 ^ 2 * F 4 ^ 2 * F 6 ^ 2 = X * expand 2 two_ne_zero T := by
    simp only [T, map_mul, map_ofNat, map_pow, expand_F 2 1 two_ne_zero one_ne_zero,
      expand_F 2 2 two_ne_zero two_ne_zero, expand_F 2 3 two_ne_zero (by decide)]
    ring
  have hf : F 24 ^ 2 = expand 4 (by decide) (F 6 ^ 2) := by
    rw [map_pow, expand_F 4 6 (by decide) (by decide)]
  have ht0 : coeff (4 * n) (X * expand 2 two_ne_zero T) = 0 := by
    simpa only [pow_one] using shifted_coeff_zero 2 1 (4 * n) two_ne_zero T (by omega)
  have ht2 : coeff (4 * n + 2) (X * expand 2 two_ne_zero T) = 0 := by
    simpa only [pow_one] using shifted_coeff_zero 2 1 (4 * n + 2) two_ne_zero T (by omega)
  have hf0 : coeff (4 * n) (X ^ 2 * expand 4 (by decide) (F 6 ^ 2)) = 0 :=
    shifted_coeff_zero 4 2 (4 * n) (by decide) (F 6 ^ 2) (by omega)
  constructor
  · simp only [E, ht, hf, map_add, coeff_expand_mul, ht0, hf0, add_zero]
  · simp only [E, ht, hf, map_add, coeff_expand_of_not_dvd _ _ _ (by omega : ¬4 ∣ 4 * n + 2),
      ht2, zero_add, coeff_X_pow_mul, coeff_expand_mul]

private lemma counts_zero (n : ℕ) :
    (oddDesignatedSummandsCount (8 * n) : ZMod 4) = coeff n V := by
  have h := (even_coeff (4 * n)).trans (E_coeff n).1
  simpa only [coeff_map, Int.coe_castRingHom, oddDesignatedSummandsCount,
    show 2 * (4 * n) = 8 * n by omega] using h

private lemma counts_four (n : ℕ) :
    (oddDesignatedSummandsCount (8 * n + 4) : ZMod 4) = coeff n (F 6 ^ 2) := by
  have h := (even_coeff (4 * n + 2)).trans (E_coeff n).2
  simpa only [coeff_map, Int.coe_castRingHom, oddDesignatedSummandsCount,
    show 2 * (4 * n + 2) = 8 * n + 4 by omega] using h

end oddDesignatedSummandsCount_eight_dissection_mod_four

local notation "𝔣" => qEulerProduct

open oddDesignatedSummandsCount_eight_dissection_mod_four in
/-- **$PD_2(8n)$ and $PD_2(8n+4)$ modulo 4.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ in the ring
of integer power series in $q$, and let $PD_2(n)$ be the number of partitions of $n$ with
designated summands in which every part is odd. For every $n \ge 0$, the coefficient of $q^n$ in
$f_3^2 \sum_{k \ge 0} PD_2(8k) q^k$ is congruent modulo $4$ to the coefficient of $q^n$ in
$f_1^6$, and $PD_2(8n + 4)$ is congruent modulo $4$ to the coefficient of $q^n$ in $f_6^2$.

Since $f_3$ is invertible, this says $\sum_{n \ge 0} PD_2(8n) q^n \equiv f_1^6 / f_3^2$ and
$\sum_{n \ge 0} PD_2(8n + 4) q^n \equiv f_6^2$ coefficientwise modulo $4$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Corollary 3
(`integers-2024-A16-cor-3`). -/
public theorem oddDesignatedSummandsCount_eight_dissection_mod_four (n : ℕ) :
    coeff n (𝔣 3 ^ 2 * PowerSeries.mk (fun k => oddDesignatedSummandsCount (8 * k))) ≡
      coeff n (𝔣 1 ^ 6) [ZMOD 4] ∧
    oddDesignatedSummandsCount (8 * n + 4) ≡ coeff n (𝔣 6 ^ 2) [ZMOD 4]
    := by
  constructor
  · apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
    have hm : PowerSeries.map (Int.castRingHom (ZMod 4))
        (PowerSeries.mk (fun k => oddDesignatedSummandsCount (8 * k))) = V := by
      ext k
      simpa only [coeff_map, coeff_mk, Int.coe_castRingHom] using counts_zero k
    have he : PowerSeries.map (Int.castRingHom (ZMod 4)) (qEulerProduct 3 ^ 2 *
        PowerSeries.mk (fun k => oddDesignatedSummandsCount (8 * k))) =
        PowerSeries.map (Int.castRingHom (ZMod 4)) (qEulerProduct 1 ^ 6) := by
      rw [map_mul, map_pow, hm, mul_comm, V_mul, map_pow]
    simpa only [coeff_map, Int.coe_castRingHom] using congrArg (coeff n) he
  · apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
    simpa only [← map_pow, coeff_map, Int.coe_castRingHom] using counts_four n

end MetaMathlibExt
