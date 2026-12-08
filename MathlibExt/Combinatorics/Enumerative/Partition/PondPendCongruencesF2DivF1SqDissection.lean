/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# Three-dissection of the reciprocal square-theta Euler quotient

Multiplying the two nontrivial cube-root twists of the square-theta dissection and evaluating
the product of all three twists of each Euler product gives the denominator-cleared
three-dissection of `qEulerProduct 2 / qEulerProduct 1 ^ 2`.

James A. Sellers, *Elementary Proofs of Congruences for POND and PEND
Partitions*, Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999).
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

private noncomputable abbrev castSeries := PowerSeries.map (Int.castRingHom ℂ)

private noncomputable abbrev f (k : ℕ) := castSeries (qEulerProduct k)

private lemma twisted_prod (d : ℕ) (hd : d ≠ 0) (z : ℂ) :
    HasProd (fun n : ℕ ↦ 1 - (C z * X : ℂ⟦X⟧) ^ (d * (n + 1)))
      (rescale z (f d)) := by
  let T := (rescale z).comp (castSeries.comp (expand (R := ℤ) d hd).toRingHom)
  have hc : Continuous T := by
    apply continuous_iff_continuousAt.mpr
    intro F
    apply (WithPiTopology.tendsto_iff_coeff_tendsto ..).mpr
    intro n
    simp only [T, RingHom.coe_comp, Function.comp_apply, coeff_rescale, castSeries, coeff_map]
    change Filter.Tendsto (fun i : ℤ⟦X⟧ ↦ z ^ n *
      (Int.castRingHom ℂ) (coeff n (expand d hd i))) (nhds F)
      (nhds (z ^ n * (Int.castRingHom ℂ) (coeff n (expand d hd F))))
    simp only [coeff_expand, apply_ite, map_zero]
    split_ifs
    · exact tendsto_const_nhds.mul
        ((continuous_of_discreteTopology (f := Int.castRingHom ℂ)).continuousAt.comp
          (WithPiTopology.continuous_coeff ℤ _).continuousAt)
    · simp
  simpa [T, Function.comp_def, f, qEulerProduct_eq_expand d hd, ← pow_mul] using
    (WithPiTopology.hasProd_one_sub_X_pow ℤ).map T hc

private lemma sparse_prod (d : ℕ) (hd : d ≠ 0) :
    HasProd (fun n : ℕ ↦ if 3 ∣ n + 1 then 1 - (X : ℂ⟦X⟧) ^ (d * (n + 1)) else 1)
      (f (3 * d)) := by
  let g (k : ℕ) := 3 * k + 2
  have hg : Function.Injective g := by intro i j h; dsimp [g] at h; omega
  apply (hg.hasProd_iff ?_).mp
  · have h := twisted_prod (3 * d) (by omega) 1
    simp only [rescale_one, RingHom.id_apply] at h
    apply h.congr_fun
    intro k
    simp [g, show 3 * k + 2 + 1 = 3 * (k + 1) by omega, mul_left_comm, mul_assoc]
  · intro n hn
    have h : ¬ 3 ∣ n + 1 := by
      intro h
      exact hn ⟨n / 3, by dsimp [g]; omega⟩
    simp [h]

private lemma triple_factor (z : ℂ) (hz : IsPrimitiveRoot z 3) (m : ℕ) :
    (1 - (X : ℂ⟦X⟧) ^ m) * (1 - (C z * X) ^ m) *
        (1 - (C (z ^ 2) * X) ^ m) =
      if 3 ∣ m then (1 - X ^ m) ^ 3 else 1 - X ^ (3 * m) := by
  have htw (u : ℂ) : (C u * X : ℂ⟦X⟧) ^ m = C (u ^ m) * X ^ m := by
    rw [mul_pow, ← C.map_pow]
  rw [htw z, htw (z ^ 2), show (z ^ 2) ^ m = (z ^ m) ^ 2 by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 m]]
  by_cases hm : 3 ∣ m
  · simp only [hm, ↓reduceIte, (hz.pow_eq_one_iff_dvd m).mpr hm, map_one,
      one_pow, one_mul]
    ring
  · have hr := hz.pow_of_coprime m
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hm).symm
    have hs : 1 + C (z ^ m) + (C (z ^ m) : ℂ⟦X⟧) ^ 2 = 0 := by
      have h := congrArg (C : ℂ →+* ℂ⟦X⟧) (hr.geom_sum_eq_zero (by decide))
      simpa [Finset.sum_range_succ] using h
    have h3 : (C (z ^ m) : ℂ⟦X⟧) ^ 3 = 1 := by
      simpa using congrArg (C : ℂ →+* ℂ⟦X⟧) hr.pow_eq_one
    simp only [hm, ↓reduceIte, C.map_pow] at hs h3 ⊢
    rw [show 3 * m = m * 3 by omega, pow_mul]
    linear_combination ((X ^ m) ^ 2 - X ^ m) * hs +
      ((X ^ m) ^ 2 - (X ^ m) ^ 3) * h3

private lemma triple_euler (z : ℂ) (hz : IsPrimitiveRoot z 3) (d : ℕ) (hd : d ≠ 0)
    (hc : ¬ 3 ∣ d) :
    f d * rescale z (f d) * rescale (z ^ 2) (f d) * f (9 * d) = f (3 * d) ^ 4 := by
  have hn := ((twisted_prod d hd 1).mul (twisted_prod d hd z)).mul
    (twisted_prod d hd (z ^ 2))
  simp only [map_one, one_mul, rescale_one, RingHom.id_apply] at hn
  have hl := hn.mul (sparse_prod (3 * d) (by omega))
  have hr := (twisted_prod (3 * d) (by omega) 1).mul ((sparse_prod d hd).pow 3)
  simp only [map_one, one_mul, rescale_one, RingHom.id_apply,
    show 3 * (3 * d) = 9 * d by omega] at hl hr
  have he := hl.unique (hr.congr_fun (fun n ↦ by
    simp only [triple_factor z hz, (by decide : Nat.Prime 3).dvd_mul, or_iff_right hc]
    by_cases h : 3 ∣ n + 1 <;> simp [h, mul_assoc, mul_comm, mul_left_comm]))
  simpa [pow_succ, mul_comm] using he

private lemma fixed_euler (z : ℂ) (k : ℕ) (hk : k ≠ 0) (hz : z ^ k = 1) :
    rescale z (f k) = f k := by
  apply (twisted_prod k hk z).unique
  have h := twisted_prod k hk 1
  simp only [map_one, one_mul, rescale_one, RingHom.id_apply] at h
  apply h.congr_fun
  intro n
  rw [mul_pow, pow_mul, ← C.map_pow, hz, map_one, one_pow, one_mul]

private lemma twisted_dissection (z : ℂ) (hz : IsPrimitiveRoot z 3) :
    rescale z (f 1) ^ 2 * f 6 * f 9 * f 18 =
      rescale z (f 2) * (f 6 * f 9 ^ 3 - C z * (2 * X * f 3 * f 18 ^ 3)) := by
  have h := congrArg (rescale z) (congrArg castSeries qEulerProduct_sq_div_three_dissection)
  have hf (k : ℕ) (hk : k ≠ 0) (hd : 3 ∣ k) : rescale z (f k) = f k :=
    fixed_euler z k hk ((hz.pow_eq_one_iff_dvd k).mpr hd)
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_X, rescale_X] at h
  change rescale z (f 1) ^ 2 * rescale z (f 6) * rescale z (f 9) * rescale z (f 18) =
    rescale z (f 2) * rescale z (f 6) * rescale z (f 9) ^ 3 -
      2 * (C z * X) * rescale z (f 2) * rescale z (f 3) * rescale z (f 18) ^ 3 at h
  rw [hf 3 (by decide) (by decide), hf 6 (by decide) (by decide),
    hf 9 (by decide) (by decide), hf 18 (by decide) (by decide)] at h
  linear_combination h

private lemma cancel_twists {R : Type*} [CommRing R] (a b d e g h u v w t S : R)
    (hpair : (u * v) ^ 2 * (e * g * h) ^ 2 = w * t * S)
    (hn1 : a * u * v * g = d ^ 4) (hn2 : b * w * t * h = e ^ 4)
    (hu : IsUnit ((e * g) ^ 2)) : b * d ^ 8 * h ^ 3 = a ^ 2 * e ^ 2 * S := by
  apply hu.mul_left_inj.mp
  calc
    _ = b * h * (e * g * h) ^ 2 * (d ^ 4) ^ 2 := by ring
    _ = b * h * (e * g * h) ^ 2 * (a * u * v * g) ^ 2 := by rw [hn1]
    _ = a ^ 2 * b * g ^ 2 * h * ((u * v) ^ 2 * (e * g * h) ^ 2) := by ring
    _ = a ^ 2 * b * g ^ 2 * h * (w * t * S) := by rw [hpair]
    _ = a ^ 2 * g ^ 2 * (b * w * t * h) * S := by ring
    _ = a ^ 2 * g ^ 2 * e ^ 4 * S := by rw [hn2]
    _ = _ := by ring

local notation "𝔣" => qEulerProduct

/-- **3-dissection of $f_2 / f_1^2$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the
Euler products in $\mathbb{Z}[[q]]$. Then
$f_2 f_3^8 f_{18}^3 = f_1^2 f_6^4 f_9^6 + 2 q f_1^2 f_3 f_6^3 f_9^3 f_{18}^3 +
4 q^2 f_1^2 f_3^2 f_6^2 f_{18}^6$.

Since each $f_k$ with $k \ge 1$ has constant term $1$, dividing both sides by
$f_1^2 f_3^8 f_{18}^3$ shows that this is equivalent to
$f_2 / f_1^2 = f_6^4 f_9^6 / (f_3^8 f_{18}^3) + 2 q f_6^3 f_9^3 / f_3^7 +
4 q^2 f_6^2 f_{18}^3 / f_3^6$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 11 (`jis-2024-24.4.7-lem-11`). -/
public theorem f2_div_f1_sq_dissection :
    𝔣 2 * 𝔣 3 ^ 8 * 𝔣 18 ^ 3 =
      𝔣 1 ^ 2 * 𝔣 6 ^ 4 * 𝔣 9 ^ 6
      + 2 * X * 𝔣 1 ^ 2 * 𝔣 3 * 𝔣 6 ^ 3 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3
      + 4 * X ^ 2 * 𝔣 1 ^ 2 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 * 𝔣 18 ^ 6
    := by
  apply map_injective (Int.castRingHom ℂ) Int.cast_injective
  simp only [map_add, map_mul, map_pow, map_ofNat, map_X]
  change f 2 * f 3 ^ 8 * f 18 ^ 3 =
    f 1 ^ 2 * f 6 ^ 4 * f 9 ^ 6 +
      2 * X * f 1 ^ 2 * f 3 * f 6 ^ 3 * f 9 ^ 3 * f 18 ^ 3 +
      4 * X ^ 2 * f 1 ^ 2 * f 3 ^ 2 * f 6 ^ 2 * f 18 ^ 6
  let z := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hz : IsPrimitiveRoot z 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  let c : ℂ⟦X⟧ := C z
  let A := f 6 * f 9 ^ 3
  let B := 2 * X * f 3 * f 18 ^ 3
  let D := f 6 * f 9 * f 18
  let S := A ^ 2 + A * B + B ^ 2
  have hs : 1 + c + c ^ 2 = 0 := by
    simpa [c, Finset.sum_range_succ] using
      congrArg (C : ℂ →+* ℂ⟦X⟧) (hz.geom_sum_eq_zero (by decide))
  have hc : c ^ 3 = 1 := by
    simpa [c] using congrArg (C : ℂ →+* ℂ⟦X⟧) hz.pow_eq_one
  have hp : (A - c * B) * (A - c ^ 2 * B) = S := by
    dsimp only [S]
    linear_combination -A * B * hs + B ^ 2 * hc
  have h1 : rescale z (f 1) ^ 2 * D = rescale z (f 2) * (A - c * B) := by
    simpa only [D, A, B, c, mul_assoc] using twisted_dissection z hz
  have h2 : rescale (z ^ 2) (f 1) ^ 2 * D =
      rescale (z ^ 2) (f 2) * (A - c ^ 2 * B) := by
    simpa only [D, A, B, c, C.map_pow, mul_assoc] using
      twisted_dissection (z ^ 2) (hz.pow_of_coprime 2 (by decide))
  have hpair : (rescale z (f 1) * rescale (z ^ 2) (f 1)) ^ 2 * D ^ 2 =
      rescale z (f 2) * rescale (z ^ 2) (f 2) * S := by
    calc
      _ = (rescale z (f 1) ^ 2 * D) *
          (rescale (z ^ 2) (f 1) ^ 2 * D) := by ring
      _ = _ := by rw [h1, h2, mul_mul_mul_comm, hp]
  have hn1 := triple_euler z hz 1 (by decide) (by decide)
  have hn2 := triple_euler z hz 2 (by decide) (by decide)
  norm_num only at hn1 hn2
  have hu : IsUnit ((f 6 * f 9) ^ 2) := by
    have h : IsUnit ((𝔣 6 * 𝔣 9) ^ 2) := by
      apply isUnit_iff_constantCoeff.mpr
      simp (disch := decide) [constantCoeff_qEulerProduct]
    simpa only [map_mul, map_pow, f] using h.map castSeries
  have he := cancel_twists (f 1) (f 2) (f 3) (f 6) (f 9) (f 18)
    (rescale z (f 1)) (rescale (z ^ 2) (f 1))
    (rescale z (f 2)) (rescale (z ^ 2) (f 2)) S hpair hn1 hn2 hu
  dsimp [S, A, B] at he
  linear_combination he

end

end MetaMathlibExt
