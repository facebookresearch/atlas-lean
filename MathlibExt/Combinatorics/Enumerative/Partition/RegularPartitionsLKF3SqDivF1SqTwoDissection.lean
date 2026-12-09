/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct

/-!
# The 2-dissection of `f₃² / f₁²`

This module proves the Euler-product identity with denominators cleared, combining the
product and reciprocal dissections of `f₁ * f₃` with the reciprocal fourth-power dissection.
Constant terms and the degree-one coefficient select the signs.

Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Lemma 9 (`jis-2025-25.6.1-lem-9`).
-/

open PowerSeries

namespace MetaMathlibExt

private lemma norm_relation {F : Type*} [Field F] [CharZero F]
    (z t u L : F) (hz : z ≠ 0) (hL : L ≠ 0)
    (hzp : 1 + z ≠ 0) (hzz : 1 + z ^ 2 ≠ 0)
    (hu : u = t * z)
    (hp : L ^ 2 * (1 - z) ^ 2 * (1 + t) * (1 + z * u) = (1 + z) ^ 2)
    (hm : L ^ 2 * (1 + z) ^ 2 * (1 - t) * (1 - z * u) = (1 - z) ^ 2) :
    L ^ 2 * (1 - u) ^ 2 = 1 ∧
      (1 - u) * (1 + z ^ 2 - 2 * u) ^ 2 = (1 - z ^ 2) ^ 2 * (1 - t ^ 2) := by
  subst u
  have he : (1 - z) ^ 4 * (1 + t) * (1 + t * z ^ 2) =
      (1 + z) ^ 4 * (1 - t) * (1 - t * z ^ 2) := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 hL))
    linear_combination (norm := ring) (1 - z) ^ 2 * hp - (1 + z) ^ 2 * hm
  have hf : t * z * (1 + 6 * z ^ 2 + z ^ 4) -
      4 * z ^ 2 * (1 + (t * z) ^ 2) = 0 := by
    apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : F) ≠ 0) hzz))
    linear_combination (norm := ring) z * he
  have hd : (1 - z) ^ 2 * (1 + t) * (1 + t * z ^ 2) =
      (1 + z) ^ 2 * (1 - t * z) ^ 2 := by
    apply (mul_left_cancel₀ hz)
    linear_combination (norm := ring) hf
  constructor
  · apply (mul_left_cancel₀ (pow_ne_zero 2 hzp))
    linear_combination (norm := ring) hp - L ^ 2 * hd
  · apply (mul_left_cancel₀ (pow_ne_zero 2 hz))
    linear_combination (norm := ring) (t * z - z ^ 2) * hf

private lemma even_square {F : Type*} [Field F] (z t u L H : F)
    (hL : L * (1 - u) = 1)
    (hH : H ^ 2 * L * (1 - z ^ 2) ^ 2 * (1 - t ^ 2) = 1)
    (hg : (1 - u) * (1 + z ^ 2 - 2 * u) ^ 2 =
      (1 - z ^ 2) ^ 2 * (1 - t ^ 2)) :
    (H * (1 + z ^ 2 - 2 * u)) ^ 2 = 1 := by
  linear_combination (norm := ring)
    hH - H ^ 2 * (1 + z ^ 2 - 2 * u) ^ 2 * hL + H ^ 2 * L * hg

private lemma normalize_products {F : Type*} [Field F]
    (a b c d e v g h x sa sb z t u A D D₃ C : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (he0 : e ≠ 0) (hv0 : v ≠ 0)
    (hg0 : g ≠ 0) (hh0 : h ≠ 0)
    (hzdef : z = x * d ^ 6 * e ^ 2 * h ^ 4 / (c ^ 2 * v ^ 4 * g ^ 6))
    (htdef : t = 4 * x * c ^ 4 * v ^ 8 / d ^ 12)
    (hudef : u = 4 * x ^ 2 * c ^ 2 * e ^ 2 * v ^ 4 * h ^ 4 / (d ^ 6 * g ^ 6))
    (hA : A = c * v ^ 2 * g ^ 4 / (d ^ 2 * e * h ^ 2))
    (hD : D = d ^ 14 / (c ^ 14 * v ^ 4))
    (hD₃ : D₃ = g ^ 14 / (e ^ 14 * h ^ 4))
    (hC : C = c ^ 3 * e ^ 3 / (d * g))
    (hP : a * b * c * d ^ 2 * e * v ^ 2 * g ^ 2 * h ^ 2 =
      c ^ 2 * v ^ 4 * g ^ 6 - x * d ^ 6 * e ^ 2 * h ^ 4)
    (hQ : c ^ 4 * d * e ^ 4 * v ^ 2 * g * h ^ 2 =
      a * b * c ^ 2 * v ^ 4 * g ^ 6 + x * a * b * d ^ 6 * e ^ 2 * h ^ 4)
    (hR : c ^ 14 * v ^ 4 = a ^ 4 * d ^ 14 + 4 * x * a ^ 4 * c ^ 4 * d ^ 2 * v ^ 8)
    (hR3 : e ^ 14 * h ^ 4 = b ^ 4 * g ^ 14 + 4 * x ^ 3 * b ^ 4 * e ^ 4 * g ^ 2 * h ^ 8)
    (hPs : sa * sb * c * d ^ 2 * e * v ^ 2 * g ^ 2 * h ^ 2 =
      c ^ 2 * v ^ 4 * g ^ 6 - -x * d ^ 6 * e ^ 2 * h ^ 4)
    (hRs : c ^ 14 * v ^ 4 = sa ^ 4 * d ^ 14 + 4 * -x * sa ^ 4 * c ^ 4 * d ^ 2 * v ^ 8)
    (hR3s : e ^ 14 * h ^ 4 = sb ^ 4 * g ^ 14 + 4 * (-x) ^ 3 * sb ^ 4 * e ^ 4 * g ^ 2 * h ^ 8) :
    a * b = A * (1 - z) ∧ sa * sb = A * (1 + z) ∧ (a * b) * (sa * sb) = C ∧
      a ^ 4 * D * (1 + t) = 1 ∧ b ^ 4 * D₃ * (1 + z * u) = 1 ∧
      sa ^ 4 * D * (1 - t) = 1 ∧ sb ^ 4 * D₃ * (1 - z * u) = 1 := by
  have hp : a * b = A * (1 - z) := by
    rw [hzdef]
    rw [hA]
    field_simp [hc0, hd0, he0, hv0, hg0, hh0]
    linear_combination (norm := ring) hP
  have hps : sa * sb = A * (1 + z) := by
    rw [hzdef]
    rw [hA]
    field_simp [hc0, hd0, he0, hv0, hg0, hh0]
    linear_combination (norm := ring) hPs
  have hprod : (a * b) * (sa * sb) = C := by
    rw [hps, hzdef]
    rw [hA, hC]
    field_simp [hc0, hd0, he0, hv0, hg0, hh0]
    linear_combination (norm := ring) -hQ
  have h₁ : a ^ 4 * D * (1 + t) = 1 := by
    rw [htdef]
    rw [hD]
    field_simp [hc0, hd0, hv0]
    linear_combination (norm := ring) -hR
  have h₃ : b ^ 4 * D₃ * (1 + z * u) = 1 := by
    rw [hzdef, hudef]
    rw [hD₃]
    field_simp [hc0, hd0, he0, hv0, hg0, hh0]
    linear_combination (norm := ring) -hR3
  have h₁s : sa ^ 4 * D * (1 - t) = 1 := by
    rw [htdef]
    rw [hD]
    field_simp [hc0, hd0, hv0]
    linear_combination (norm := ring) -hRs
  have h₃s : sb ^ 4 * D₃ * (1 - z * u) = 1 := by
    rw [hzdef, hudef]
    rw [hD₃]
    field_simp [hc0, hd0, he0, hv0, hg0, hh0]
    linear_combination (norm := ring) -hR3s
  exact ⟨hp, hps, hprod, h₁, h₃, h₁s, h₃s⟩

private lemma theta_norm {F : Type*} [Field F]
    (a c d e v g h sa z t A D C L H : F)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (he0 : e ≠ 0) (hv0 : v ≠ 0)
    (hg0 : g ≠ 0) (hh0 : h ≠ 0)
    (hA : A = c * v ^ 2 * g ^ 4 / (d ^ 2 * e * h ^ 2))
    (hD : D = d ^ 14 / (c ^ 14 * v ^ 4))
    (hC : C = c ^ 3 * e ^ 3 / (d * g))
    (hLdef : L = d ^ 6 * g ^ 6 / (c ^ 4 * e ^ 4 * v ^ 2 * h ^ 2))
    (hHdef : H = d ^ 6 * g ^ 6 * v / (c ^ 7 * e ^ 3 * h ^ 3))
    (h₁ : a ^ 4 * D * (1 + t) = 1)
    (h₁s : sa ^ 4 * D * (1 - t) = 1)
    (hsigned : sa * a * d = c ^ 3)
    (hKz : A ^ 2 * (1 - z ^ 2) = C) :
    H ^ 2 * L * (1 - z ^ 2) ^ 2 * (1 - t ^ 2) = 1 := by
  have hDnorm : D ^ 2 * (1 - t ^ 2) = d ^ 4 / c ^ 12 := by
    have hdd : (sa * a) ^ 4 * D ^ 2 * (1 - t ^ 2) = 1 := by
      calc
        _ = (sa ^ 4 * D * (1 - t)) * (a ^ 4 * D * (1 + t)) := by ring
        _ = 1 := by rw [h₁s, h₁, one_mul]
    have hsa : sa * a = c ^ 3 / d := (eq_div_iff hd0).mpr hsigned
    rw [hsa] at hdd
    field_simp [hc0, hd0] at hdd ⊢
    linear_combination (norm := ring) hdd
  have hA0 : A ≠ 0 := by
    rw [hA]
    exact div_ne_zero (by positivity) (by positivity)
  have hHnorm : H ^ 2 * L * (1 - z ^ 2) ^ 2 * (1 - t ^ 2) = 1 := by
    have hzC : 1 - z ^ 2 = C / A ^ 2 := (eq_div_iff (pow_ne_zero 2 hA0)).mpr (by
      simpa only [mul_comm] using hKz)
    rw [hzC, hHdef, hLdef]
    rw [hA, hC]
    field_simp [hc0, hd0, he0, hv0, hg0, hh0]
    rw [hD] at hDnorm
    field_simp [hc0, hv0] at hDnorm
    linear_combination (norm := ring) hDnorm
  exact hHnorm

private lemma quotient_candidates {F : Type*} [Field F]
    (a b c d e v g h x sa sb z t u A D C L H U V : F)
    (ha0 : a ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (he0 : e ≠ 0)
    (hv0 : v ≠ 0) (hg0 : g ≠ 0) (hh0 : h ≠ 0)
    (hA : A = c * v ^ 2 * g ^ 4 / (d ^ 2 * e * h ^ 2))
    (hD : D = d ^ 14 / (c ^ 14 * v ^ 4))
    (hC : C = c ^ 3 * e ^ 3 / (d * g))
    (hL : L = d ^ 6 * g ^ 6 / (c ^ 4 * e ^ 4 * v ^ 2 * h ^ 2))
    (hH : H = d ^ 6 * g ^ 6 * v / (c ^ 7 * e ^ 3 * h ^ 3))
    (hU : U = d ^ 4 * e * g ^ 2 / (c ^ 5 * v * h))
    (hV : V = 2 * d * e ^ 2 * v * h / (c ^ 4 * g))
    (hW : u = 4 * x ^ 2 * c ^ 2 * e ^ 2 * v ^ 4 * h ^ 4 / (d ^ 6 * g ^ 6))
    (hu : u = t * z)
    (hp : a * b = A * (1 - z)) (hps : sa * sb = A * (1 + z))
    (hprod : (a * b) * (sa * sb) = C)
    (h₁ : a ^ 4 * D * (1 + t) = 1) (h₁s : sa ^ 4 * D * (1 - t) = 1)
    (hsigned : sa * a * d = c ^ 3)
    (hLnorm : L * (1 - u) = 1) (hHsign : H * (1 + z ^ 2 - 2 * u) = 1) :
    b ^ 2 / a ^ 2 = U + x * V ∨ b ^ 2 / a ^ 2 = U - x * V := by
  have hsa0 : sa ≠ 0 := by
    intro hzero
    rw [hzero] at h₁s
    simp at h₁s
  let r := b ^ 2 / a ^ 2
  let s := sb ^ 2 / sa ^ 2
  have hr : r = (a * b) ^ 2 * D * (1 + t) := by
    dsimp [r]
    field_simp [ha0]
    linear_combination (norm := ring) -b ^ 2 * h₁
  have hs : s = (sa * sb) ^ 2 * D * (1 - t) := by
    dsimp [s]
    field_simp [hsa0]
    linear_combination (norm := ring) -sb ^ 2 * h₁s
  have hAU : A ^ 2 * D = U * H := by
    rw [hA, hD, hU, hH]
    field_simp [hc0, hd0, he0, hv0, hg0, hh0]
  have hsum : r + s = 2 * U := by
    calc
      _ = 2 * (A ^ 2 * D) * (1 + z ^ 2 - 2 * u) := by
        rw [hr, hs, hp, hps, hu]
        ring
      _ = 2 * U * (H * (1 + z ^ 2 - 2 * u)) := by rw [hAU]; ring
      _ = _ := by rw [hHsign, mul_one]
  have hsa : a * sa = c ^ 3 / d := (eq_div_iff hd0).mpr (by
    simpa only [mul_comm] using hsigned)
  have hbs : b * sb = C * d / c ^ 3 := by
    have hprod' : (a * sa) * (b * sb) = C := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hprod
    rw [hsa] at hprod'
    field_simp [hc0, hd0] at hprod' ⊢
    linear_combination (norm := ring) hprod'
  have hUnorm : U ^ 2 = C ^ 2 * d ^ 4 / c ^ 12 * L := by
    rw [hU, hC, hL]
    field_simp [hc0, hd0, he0, hv0, hg0, hh0]
  have hnorm : r * s = U ^ 2 * (1 - u) := by
    calc
      _ = ((b * sb) / (a * sa)) ^ 2 := by
        dsimp [r, s]
        field_simp
      _ = C ^ 2 * d ^ 4 / c ^ 12 := by
        rw [hbs, hsa]
        field_simp [hc0, hd0]
      _ = _ := by rw [hUnorm, mul_assoc, hLnorm, mul_one]
  have hUV : U ^ 2 * u = (x * V) ^ 2 := by
    rw [hU, hV, hW]
    field_simp [hc0, hd0, he0, hv0, hg0, hh0]
    ring
  have hsq : (r - U) ^ 2 = (x * V) ^ 2 := by
    linear_combination (norm := ring) r * hsum - hnorm + hUV
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · left
    linear_combination (norm := ring) h
  · right
    linear_combination (norm := ring) h

private lemma map_normalizations {F : Type*} [Field F]
    (φ : ℤ⟦X⟧ →+* F) (J : ℕ → ℤ⟦X⟧) (c d e v g h x : F)
    (Z T W Λ Θ U V : ℤ⟦X⟧)
    (hJ : ∀ k : ℕ, 1 ≤ k → φ (J k) = (φ (qEulerProduct k))⁻¹)
    (hc : φ (qEulerProduct 2) = c) (hd : φ (qEulerProduct 4) = d)
    (he : φ (qEulerProduct 6) = e) (hv : φ (qEulerProduct 8) = v)
    (hg : φ (qEulerProduct 12) = g) (hh : φ (qEulerProduct 24) = h) (hx : φ X = x)
    (hZ : Z = X * qEulerProduct 4 ^ 6 * qEulerProduct 6 ^ 2 * qEulerProduct 24 ^ 4 * J 2 ^ 2 *
      J 8 ^ 4 * J 12 ^ 6)
    (hT : T = 4 * X * qEulerProduct 2 ^ 4 * qEulerProduct 8 ^ 8 * J 4 ^ 12)
    (hW : W = 4 * X ^ 2 * qEulerProduct 2 ^ 2 * qEulerProduct 6 ^ 2 * qEulerProduct 8 ^ 4 *
      qEulerProduct 24 ^ 4 * J 4 ^ 6 * J 12 ^ 6)
    (hΛ : Λ = qEulerProduct 4 ^ 6 * qEulerProduct 12 ^ 6 * J 2 ^ 4 * J 6 ^ 4 * J 8 ^ 2 * J 24 ^ 2)
    (hΘ : Θ = qEulerProduct 4 ^ 6 * qEulerProduct 12 ^ 6 * qEulerProduct 8 * J 2 ^ 7 *
      J 6 ^ 3 * J 24 ^ 3)
    (hU : U = qEulerProduct 4 ^ 4 * qEulerProduct 6 * qEulerProduct 12 ^ 2 * J 2 ^ 5 * J 8 * J 24)
    (hV : V = 2 * qEulerProduct 4 * qEulerProduct 6 ^ 2 * qEulerProduct 8 * qEulerProduct 24 *
      J 2 ^ 4 * J 12)
    : φ Z = x * d ^ 6 * e ^ 2 * h ^ 4 / (c ^ 2 * v ^ 4 * g ^ 6) ∧
      φ T = 4 * x * c ^ 4 * v ^ 8 / d ^ 12 ∧
      φ W = 4 * x ^ 2 * c ^ 2 * e ^ 2 * v ^ 4 * h ^ 4 / (d ^ 6 * g ^ 6) ∧
      φ Λ = d ^ 6 * g ^ 6 / (c ^ 4 * e ^ 4 * v ^ 2 * h ^ 2) ∧
      φ Θ = d ^ 6 * g ^ 6 * v / (c ^ 7 * e ^ 3 * h ^ 3) ∧
      φ U = d ^ 4 * e * g ^ 2 / (c ^ 5 * v * h) ∧
      φ V = 2 * d * e ^ 2 * v * h / (c ^ 4 * g) := by
  have hzdef : φ Z = x * d ^ 6 * e ^ 2 * h ^ 4 / (c ^ 2 * v ^ 4 * g ^ 6) := by
    simp only [hZ, map_mul, map_pow, hJ 2 (by decide), hJ 8 (by decide), hJ 12 (by decide)]
    simp only [hc, hd, he, hv, hg, hh, hx]
    field_simp
  have htdef : φ T = 4 * x * c ^ 4 * v ^ 8 / d ^ 12 := by
    simp only [hT, map_mul, map_pow, map_ofNat, hJ 4 (by decide)]
    simp only [hc, hd, hv, hx]
    field_simp
  have hudef : φ W = 4 * x ^ 2 * c ^ 2 * e ^ 2 * v ^ 4 * h ^ 4 / (d ^ 6 * g ^ 6) := by
    simp only [hW, map_mul, map_pow, map_ofNat, hJ 4 (by decide), hJ 12 (by decide)]
    simp only [hc, hd, he, hv, hg, hh, hx]
    field_simp
  have hLdef : φ Λ = d ^ 6 * g ^ 6 / (c ^ 4 * e ^ 4 * v ^ 2 * h ^ 2) := by
    simp only [hΛ, map_mul, map_pow, hJ 2 (by decide), hJ 6 (by decide),
      hJ 8 (by decide), hJ 24 (by decide)]
    simp only [hc, hd, he, hv, hg, hh]
    field_simp
  have hHdef : φ Θ = d ^ 6 * g ^ 6 * v / (c ^ 7 * e ^ 3 * h ^ 3) := by
    simp only [hΘ, map_mul, map_pow, hJ 2 (by decide), hJ 6 (by decide), hJ 24 (by decide)]
    simp only [hc, hd, he, hv, hg, hh]
    field_simp
  have hUdef : φ U = d ^ 4 * e * g ^ 2 / (c ^ 5 * v * h) := by
    simp only [hU, map_mul, map_pow, hJ 2 (by decide), hJ 8 (by decide), hJ 24 (by decide)]
    simp only [hc, hd, he, hv, hg, hh]
    field_simp
  have hVdef : φ V = 2 * d * e ^ 2 * v * h / (c ^ 4 * g) := by
    simp only [hV, map_mul, map_pow, map_ofNat, hJ 2 (by decide), hJ 12 (by decide)]
    simp only [hc, hd, he, hv, hg, hh]
    field_simp
  exact ⟨hzdef, htdef, hudef, hLdef, hHdef, hUdef, hVdef⟩

@[expose] public section

local notation "𝔣" => qEulerProduct

/-- **The 2-dissection of $f_3^2/f_1^2$.** Write $f_k = (q^k; q^k)_\infty$ for the Euler products.
In the ring of integer power series in $q$,
$$
f_3^2 f_2^5 f_8 f_{12} f_{24} = f_1^2 f_4^4 f_6 f_{12}^3 + 2q f_1^2 f_2 f_4 f_6^2 f_8^2 f_{24}^2.
$$
Since each $f_k$ with $k \ge 1$ has constant term $1$ and is therefore invertible, this is the
identity $f_3^2 / f_1^2 = f_4^4 f_6 f_{12}^2 / (f_2^5 f_8 f_{24}) +
2q f_4 f_6^2 f_8 f_{24} / (f_2^4 f_{12})$ with both sides multiplied by
$f_1^2 f_2^5 f_8 f_{12} f_{24}$.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Lemma 9 (`jis-2025-25.6.1-lem-9`). -/
public theorem f3_sq_div_f1_sq_two_dissection :
    𝔣 3 ^ 2 * 𝔣 2 ^ 5 * 𝔣 8 * 𝔣 12 * 𝔣 24 =
      𝔣 1 ^ 2 * 𝔣 4 ^ 4 * 𝔣 6 * 𝔣 12 ^ 3 +
        2 * X * 𝔣 1 ^ 2 * 𝔣 2 * 𝔣 4 * 𝔣 6 ^ 2 * 𝔣 8 ^ 2 * 𝔣 24 ^ 2
    := by
  let J (k : ℕ) := invOfUnit (𝔣 k) (1 : ℤˣ)
  let S := rescale (-1 : ℤ)
  let K := FractionRing ℤ⟦X⟧
  let φ : ℤ⟦X⟧ →+* K := algebraMap ℤ⟦X⟧ K
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have : CharZero ℤ⟦X⟧ := (constantCoeff : ℤ⟦X⟧ →+* ℤ).charZero
  let f (k : ℕ) := φ (𝔣 k)
  let a := f 1
  let b := f 3
  let c := f 2
  let d := f 4
  let e := f 6
  let v := f 8
  let g := f 12
  let h := f 24
  let x := φ X
  let sa := φ (S (𝔣 1))
  let sb := φ (S (𝔣 3))
  have hcc (k : ℕ) (hk : 1 ≤ k) : constantCoeff (𝔣 k) = 1 :=
    constantCoeff_qEulerProduct hk
  have hn (k : ℕ) (hk : 1 ≤ k) : f k ≠ 0 := by
    intro hz
    have hz' : 𝔣 k = 0 := hinj (by simpa only [map_zero] using hz)
    have := congrArg constantCoeff hz'
    simp only [hcc k hk, map_zero] at this
    exact one_ne_zero this
  have ha0 : a ≠ 0 := hn 1 (by decide)
  have hc0 : c ≠ 0 := hn 2 (by decide)
  have hd0 : d ≠ 0 := hn 4 (by decide)
  have he0 : e ≠ 0 := hn 6 (by decide)
  have hv0 : v ≠ 0 := hn 8 (by decide)
  have hg0 : g ≠ 0 := hn 12 (by decide)
  have hh0 : h ≠ 0 := hn 24 (by decide)
  have hJ (k : ℕ) (hk : 1 ≤ k) : φ (J k) = (f k)⁻¹ := by
    apply (mul_right_cancel₀ (hn k hk))
    rw [inv_mul_cancel₀ (hn k hk), ← map_mul]
    simpa only [J, map_one] using congrArg φ (invOfUnit_mul (𝔣 k) 1 (hcc k hk))
  have hEven (k : ℕ) (hk : k ≠ 0) (heven : Even k) : S (𝔣 k) = 𝔣 k := by
    ext n
    rw [coeff_rescale]
    by_cases hn : k ∣ n
    · obtain ⟨m, rfl⟩ := hn
      rw [pow_mul, heven.neg_one_pow, one_pow, one_mul]
    · rw [qEulerProduct_eq_expand k hk, coeff_expand_of_not_dvd _ _ _ hn, mul_zero]
  have hExpand (k : ℕ) (hk : k ≠ 0) : expand 3 (by decide) (𝔣 k) = 𝔣 (3 * k) := by
    rw [qEulerProduct_eq_expand k hk, qEulerProduct_eq_expand (3 * k) (by omega), expand_mul]
  have hsX : S X = -X := rescale_neg_one_X
  have hP := congrArg φ f1_mul_f3_two_dissection
  have hQ := congrArg φ one_div_f1_f3_two_dissection
  have hR := congrArg φ one_div_f1_pow_four_eight_twelve_two_dissection.1
  have hR3 := congrArg (φ ∘ expand 3 (by decide))
    one_div_f1_pow_four_eight_twelve_two_dissection.1
  have hPs := congrArg (φ ∘ S) f1_mul_f3_two_dissection
  have hRs := congrArg (φ ∘ S) one_div_f1_pow_four_eight_twelve_two_dissection.1
  have hR3s := congrArg (φ ∘ S ∘ expand 3 (by decide))
    one_div_f1_pow_four_eight_twelve_two_dissection.1
  simp only [Function.comp_apply, map_mul, map_pow, map_add, map_sub, map_ofNat,
    expand_X, hExpand 1 (by decide), hExpand 2 (by decide), hExpand 4 (by decide),
    hExpand 8 (by decide), hEven 2 (by decide) (by decide),
    hEven 4 (by decide) (by decide), hEven 6 (by decide) (by decide),
    hEven 8 (by decide) (by decide), hEven 12 (by decide) (by decide),
    hEven 24 (by decide) (by decide), hsX, map_neg] at hPs hRs hR3s hR3
  simp only [map_mul, map_pow, map_add, map_sub, map_ofNat] at hP hQ hR
  change a * b * c * d ^ 2 * e * v ^ 2 * g ^ 2 * h ^ 2 =
    c ^ 2 * v ^ 4 * g ^ 6 - x * d ^ 6 * e ^ 2 * h ^ 4 at hP
  change c ^ 4 * d * e ^ 4 * v ^ 2 * g * h ^ 2 =
    a * b * c ^ 2 * v ^ 4 * g ^ 6 + x * a * b * d ^ 6 * e ^ 2 * h ^ 4 at hQ
  change c ^ 14 * v ^ 4 = a ^ 4 * d ^ 14 + 4 * x * a ^ 4 * c ^ 4 * d ^ 2 * v ^ 8 at hR
  change e ^ 14 * h ^ 4 = b ^ 4 * g ^ 14 + 4 * x ^ 3 * b ^ 4 * e ^ 4 * g ^ 2 * h ^ 8 at hR3
  change sa * sb * c * d ^ 2 * e * v ^ 2 * g ^ 2 * h ^ 2 =
    c ^ 2 * v ^ 4 * g ^ 6 - -x * d ^ 6 * e ^ 2 * h ^ 4 at hPs
  change c ^ 14 * v ^ 4 = sa ^ 4 * d ^ 14 + 4 * -x * sa ^ 4 * c ^ 4 * d ^ 2 * v ^ 8 at hRs
  change e ^ 14 * h ^ 4 = sb ^ 4 * g ^ 14 + 4 * (-x) ^ 3 * sb ^ 4 * e ^ 4 * g ^ 2 * h ^ 8 at hR3s
  let Z := X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4 * J 2 ^ 2 * J 8 ^ 4 * J 12 ^ 6
  let T := 4 * X * 𝔣 2 ^ 4 * 𝔣 8 ^ 8 * J 4 ^ 12
  let W := 4 * X ^ 2 * 𝔣 2 ^ 2 * 𝔣 6 ^ 2 * 𝔣 8 ^ 4 * 𝔣 24 ^ 4 * J 4 ^ 6 * J 12 ^ 6
  let Λ := 𝔣 4 ^ 6 * 𝔣 12 ^ 6 * J 2 ^ 4 * J 6 ^ 4 * J 8 ^ 2 * J 24 ^ 2
  let Θ := 𝔣 4 ^ 6 * 𝔣 12 ^ 6 * 𝔣 8 * J 2 ^ 7 * J 6 ^ 3 * J 24 ^ 3
  let U := 𝔣 4 ^ 4 * 𝔣 6 * 𝔣 12 ^ 2 * J 2 ^ 5 * J 8 * J 24
  let V := 2 * 𝔣 4 * 𝔣 6 ^ 2 * 𝔣 8 * 𝔣 24 * J 2 ^ 4 * J 12
  let z := φ Z
  let t := φ T
  let u := φ W
  let L := φ Λ
  let H := φ Θ
  let A := c * v ^ 2 * g ^ 4 / (d ^ 2 * e * h ^ 2)
  let D := d ^ 14 / (c ^ 14 * v ^ 4)
  let D₃ := g ^ 14 / (e ^ 14 * h ^ 4)
  let C := c ^ 3 * e ^ 3 / (d * g)
  obtain ⟨hzdef, htdef, hudef, hLdef, hHdef, hUdef, hVdef⟩ :=
    map_normalizations φ J c d e v g h x Z T W Λ Θ U V hJ
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  change z = x * d ^ 6 * e ^ 2 * h ^ 4 / (c ^ 2 * v ^ 4 * g ^ 6) at hzdef
  change t = 4 * x * c ^ 4 * v ^ 8 / d ^ 12 at htdef
  change u = 4 * x ^ 2 * c ^ 2 * e ^ 2 * v ^ 4 * h ^ 4 / (d ^ 6 * g ^ 6) at hudef
  change L = d ^ 6 * g ^ 6 / (c ^ 4 * e ^ 4 * v ^ 2 * h ^ 2) at hLdef
  change H = d ^ 6 * g ^ 6 * v / (c ^ 7 * e ^ 3 * h ^ 3) at hHdef
  obtain ⟨hp, hps, hprod, h₁, h₃, h₁s, h₃s⟩ := normalize_products
    a b c d e v g h x sa sb z t u A D D₃ C hc0 hd0 he0 hv0 hg0 hh0
    hzdef htdef hudef rfl rfl rfl rfl hP hQ hR hR3 hPs hRs hR3s
  have hu : u = t * z := by
    rw [hudef, htdef, hzdef]
    field_simp [hc0, hd0, he0, hv0, hg0, hh0]
  have hLC : L ^ 2 = C ^ 2 * D * D₃ := by
    rw [hLdef]
    dsimp [C, D, D₃]
    field_simp [hc0, hd0, he0, hv0, hg0, hh0]
  have hp4 : (a * b) ^ 4 * D * D₃ * (1 + t) * (1 + z * u) = 1 := by
    calc
      _ = (a ^ 4 * D * (1 + t)) * (b ^ 4 * D₃ * (1 + z * u)) := by ring
      _ = 1 := by rw [h₁, h₃, one_mul]
  have hps4 : (sa * sb) ^ 4 * D * D₃ * (1 - t) * (1 - z * u) = 1 := by
    calc
      _ = (sa ^ 4 * D * (1 - t)) * (sb ^ 4 * D₃ * (1 - z * u)) := by ring
      _ = 1 := by rw [h₁s, h₃s, one_mul]
  have hplus : L ^ 2 * (1 - z) ^ 2 * (1 + t) * (1 + z * u) = (1 + z) ^ 2 := by
    calc
      _ = ((a * b) ^ 4 * D * D₃ * (1 + t) * (1 + z * u)) * (1 + z) ^ 2 := by
        rw [hLC, ← hprod, hp, hps]
        ring
      _ = _ := by rw [hp4, one_mul]
  have hminus : L ^ 2 * (1 + z) ^ 2 * (1 - t) * (1 - z * u) = (1 - z) ^ 2 := by
    calc
      _ = ((sa * sb) ^ 4 * D * D₃ * (1 - t) * (1 - z * u)) * (1 - z) ^ 2 := by
        rw [hLC, ← hprod, hp, hps]
        ring
      _ = _ := by rw [hps4, one_mul]
  have hccJ (k : ℕ) : constantCoeff (J k) = 1 := by simp [J]
  have hccZ : constantCoeff Z = 0 := by simp [Z]
  have hccW : constantCoeff W = 0 := by simp [W]
  have hccL : constantCoeff Λ = 1 := by
    simp only [Λ, map_mul, map_pow, hcc 4 (by decide), hcc 12 (by decide), hccJ, one_pow, one_mul]
  have hccH : constantCoeff Θ = 1 := by
    simp only [Θ, map_mul, map_pow, hcc 4 (by decide), hcc 12 (by decide), hcc 8 (by decide),
      hccJ, one_pow, one_mul]
  have hφnz (F : ℤ⟦X⟧) (hF : constantCoeff F ≠ 0) : φ F ≠ 0 := by
    intro hz
    have hz' : F = 0 := hinj (by simpa only [map_zero] using hz)
    exact hF (by rw [hz', map_zero])
  have hx0 : x ≠ 0 := by
    intro hz
    have hz' : (X : ℤ⟦X⟧) = 0 := hinj (by simpa only [map_zero] using hz)
    have := congrArg (coeff 1) hz'
    simp at this
  have hz0 : z ≠ 0 := by
    rw [hzdef]
    exact div_ne_zero (by positivity) (by positivity)
  have hL0 : L ≠ 0 := hφnz Λ (by rw [hccL]; exact one_ne_zero)
  have hzp : 1 + z ≠ 0 := by
    have := hφnz (1 + Z) (by simp [hccZ])
    simpa only [map_add, map_one] using this
  have hzz : 1 + z ^ 2 ≠ 0 := by
    have := hφnz (1 + Z ^ 2) (by simp [hccZ])
    simpa only [map_add, map_one, map_pow] using this
  obtain ⟨hLsquared, htheta⟩ := norm_relation z t u L hz0 hL0 hzp hzz hu hplus hminus
  have hSquare (F : ℤ⟦X⟧) (hF : constantCoeff F = 1) (h₂ : F ^ 2 = 1) : F = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using h₂ : F ^ 2 = (1 : ℤ⟦X⟧) ^ 2) with h | h
    · exact h
    · have := congrArg constantCoeff h
      simp only [hF, map_neg, map_one] at this
      norm_num at this
  have hLnorm : L * (1 - u) = 1 := by
    have hs : (Λ * (1 - W)) ^ 2 = 1 := hinj (by
      simpa only [map_pow, map_mul, map_sub, map_one, mul_pow] using hLsquared)
    have heq := hSquare (Λ * (1 - W)) (by simp [hccL, hccW]) hs
    simpa only [map_mul, map_sub, map_one] using congrArg φ heq
  have hsigned := congrArg φ rescale_neg_one_qEulerProduct_identity
  simp only [map_mul, map_pow] at hsigned
  change sa * a * d = c ^ 3 at hsigned
  have hKz : A ^ 2 * (1 - z ^ 2) = C := by
    rw [← hprod, hp, hps]
    ring
  have hHnorm := theta_norm a c d e v g h sa z t A D C L H
    hc0 hd0 he0 hv0 hg0 hh0 rfl rfl rfl hLdef hHdef h₁ h₁s hsigned hKz
  have hHeven := even_square z t u L H hLnorm hHnorm htheta
  have hHsign : H * (1 + z ^ 2 - 2 * u) = 1 := by
    have hs : (Θ * (1 + Z ^ 2 - 2 * W)) ^ 2 = 1 := hinj (by
      simpa only [map_pow, map_mul, map_add, map_sub, map_one, map_ofNat] using hHeven)
    have heq := hSquare (Θ * (1 + Z ^ 2 - 2 * W)) (by simp [hccH, hccZ, hccW]) hs
    simpa only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat] using congrArg φ heq
  have hcandidates := quotient_candidates a b c d e v g h x sa sb z t u A D C L H (φ U) (φ V)
    ha0 hc0 hd0 he0 hv0 hg0 hh0 rfl rfl rfl hLdef hHdef hUdef hVdef hudef
    hu hp hps hprod h₁ h₁s hsigned hLnorm hHsign
  rcases hcandidates with hcand | hcand
  · rw [hUdef, hVdef] at hcand
    field_simp [ha0, hc0, hg0, hv0, hh0] at hcand
    apply hinj
    simp only [map_mul, map_pow, map_add, map_ofNat]
    change b ^ 2 * c ^ 5 * v * g * h =
      a ^ 2 * d ^ 4 * e * g ^ 3 + 2 * x * a ^ 2 * c * d * e ^ 2 * v ^ 2 * h ^ 2
    linear_combination (norm := ring) hcand
  · rw [hUdef, hVdef] at hcand
    field_simp [ha0, hc0, hg0, hv0, hh0] at hcand
    have hminus : 𝔣 3 ^ 2 * 𝔣 2 ^ 5 * 𝔣 8 * 𝔣 12 * 𝔣 24 =
        𝔣 1 ^ 2 * 𝔣 4 ^ 4 * 𝔣 6 * 𝔣 12 ^ 3 -
          2 * X * 𝔣 1 ^ 2 * 𝔣 2 * 𝔣 4 * 𝔣 6 ^ 2 * 𝔣 8 ^ 2 * 𝔣 24 ^ 2 := by
      apply hinj
      simp only [map_mul, map_pow, map_sub, map_ofNat]
      change b ^ 2 * c ^ 5 * v * g * h =
        a ^ 2 * d ^ 4 * e * g ^ 3 - 2 * x * a ^ 2 * c * d * e ^ 2 * v ^ 2 * h ^ 2
      linear_combination (norm := ring) hcand
    have hfirst : coeff 1 (𝔣 1) = -1 := by
      rw [qEulerProduct_one]
      simpa [pentagonal_def] using (coeff_pentagonalSeries_pentagonal (R := ℤ) (1 : ℤ))
    have hrest (k : ℕ) (hk : 2 ≤ k) : coeff 1 (𝔣 k) = 0 := by
      rw [qEulerProduct_eq_expand k (by omega), coeff_expand_of_not_dvd]
      intro hdvd
      have := Nat.le_of_dvd (by decide : 0 < 1) hdvd
      omega
    have hcoeff := congrArg (coeff 1) hminus
    simp [coeff_one_mul, coeff_one_pow, hfirst, hrest, hcc] at hcoeff

end

end MetaMathlibExt
