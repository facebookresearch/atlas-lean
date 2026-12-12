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
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2SqDivF1Dissection


/-!
# The 3-dissection of `1 / (f₁ f₂)`

The two formal three-dissections for `f₁² / f₂` and `f₂² / f₁` give the product dissection.
Substitution by cube roots of unity and a finite Euler-product identity give the reciprocal
identity after taking coefficientwise limits and cancelling unit Euler products.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 9 (`jis-2024-24.4.7-lem-9`).
-/

open Finset PowerSeries Filter
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

private def truncatedProduct (R : Type*) [CommRing R] (y c : R) (n : ℕ) : R :=
  ∏ m ∈ range n, (1 - (c * y) ^ (m + 1))
private lemma cubic (R : Type*) [CommRing R] (y c : R)
    (hc : c ^ 2 + c + 1 = 0) (hc3 : c ^ 3 = 1) :
    (1 - y) * (1 - c * y) * (1 - c ^ 2 * y) = 1 - y ^ 3 := by
  linear_combination (y ^ 2 - y) * hc + (y ^ 2 - y ^ 3) * hc3
private lemma step (R : Type*) [CommRing R] (y c : R) (n : ℕ)
    (hc3 : c ^ 3 = 1) :
    truncatedProduct R y c (3 * (n + 1)) =
      truncatedProduct R y c (3 * n) *
      (1 - c * y ^ (3 * n + 1)) * (1 - c ^ 2 * y ^ (3 * n + 2)) *
      (1 - y ^ (3 * n + 3)) := by
  have hp (j : ℕ) : (c * y) ^ (3 * n + j) = c ^ j * y ^ (3 * n + j) := by
    rw [mul_pow, pow_add c, pow_mul, hc3, one_pow, one_mul]
  simp only [truncatedProduct]
  rw [show 3 * (n + 1) = ((3 * n + 1) + 1) + 1 by omega,
    prod_range_succ, prod_range_succ, prod_range_succ]
  rw [hp 1, hp 2, hp 3, hc3, pow_one, one_mul]
private lemma finite_norm (R : Type*) [CommRing R] (y c : R)
    (hc : c ^ 2 + c + 1 = 0) (hc3 : c ^ 3 = 1) (n : ℕ) :
    truncatedProduct R y 1 (3 * n) * truncatedProduct R y c (3 * n) *
      truncatedProduct R y (c ^ 2) (3 * n) * truncatedProduct R (y ^ 9) 1 n =
        truncatedProduct R (y ^ 3) 1 (3 * n) * truncatedProduct R (y ^ 3) 1 n ^ 3 := by
  have hc23 : (c ^ 2) ^ 3 = 1 := by rw [← pow_mul, Nat.mul_comm 2 3, pow_mul, hc3, one_pow]
  have hc4 : c ^ 4 = c := by rw [show 4 = 3 + 1 by rfl, pow_add, hc3, pow_one, one_mul]
  induction n with
  | zero => simp [truncatedProduct]
  | succ n ih =>
    rw [step R y 1 n (by simp), step R y c n hc3, step R y (c ^ 2) n hc23,
      step R (y ^ 3) 1 n (by simp)]
    have hs (z d : R) : truncatedProduct R z d (n + 1) =
        truncatedProduct R z d n * (1 - (d * z) ^ (n + 1)) := by
      simp only [truncatedProduct, prod_range_succ]
    rw [hs, hs]
    simp only [one_pow, one_mul, ← pow_mul, hc4]
    have ha := cubic R (y ^ (3 * n + 1)) c hc hc3
    have hb := cubic R (y ^ (3 * n + 2)) c hc hc3
    calc
      _ = (truncatedProduct R y 1 (3 * n) * truncatedProduct R y c (3 * n) *
          truncatedProduct R y (c ^ 2) (3 * n) * truncatedProduct R (y ^ 9) 1 n) *
          (1 - (y ^ 9) ^ (n + 1)) * (1 - y ^ (3 * n + 3)) ^ 3 *
          ((1 - y ^ (3 * n + 1)) * (1 - c * y ^ (3 * n + 1)) *
            (1 - c ^ 2 * y ^ (3 * n + 1))) *
          ((1 - y ^ (3 * n + 2)) * (1 - c * y ^ (3 * n + 2)) *
            (1 - c ^ 2 * y ^ (3 * n + 2))) := by ring
      _ = _ := by rw [ih, ha, hb]; ring
private noncomputable def f (k : ℕ) : ℂ⟦X⟧ := map (Int.castRingHom ℂ) (qEulerProduct k)
private lemma continuous_coeffwise (R S : Type*) [Semiring R] [Semiring S]
    [TopologicalSpace R] [TopologicalSpace S] (T : R⟦X⟧ → S⟦X⟧)
    (hT : ∀ n : ℕ, Continuous (fun F ↦ coeff n (T F))) : Continuous T := by
  apply continuous_pi
  intro d
  have hd : Finsupp.single () (d ()) = d := by ext; simp
  have h := hT (d ())
  change Continuous (fun F ↦ T F (Finsupp.single () (d ()))) at h
  simpa only [hd] using h
private lemma prod_f (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun n : ℕ ↦ (1 : ℂ⟦X⟧) - X ^ (k * (n + 1))) (f k) := by
  have hm : Continuous (map (Int.castRingHom ℂ) : ℤ⟦X⟧ → ℂ⟦X⟧) :=
    continuous_coeffwise ℤ ℂ _ fun n ↦ by
      simp only [coeff_map]
      exact (continuous_of_discreteTopology : Continuous (Int.castRingHom ℂ)).comp
        (WithPiTopology.continuous_coeff ℤ n)
  have h := ((WithPiTopology.hasProd_one_sub_X_pow ℤ).map
    (PowerSeries.map (Int.castRingHom ℂ)) hm).map (expand k hk)
      (continuous_coeffwise ℂ ℂ _ fun n ↦ by
        simp only [coeff_expand]
        split_ifs
        · exact WithPiTopology.continuous_coeff ℂ _
        · exact continuous_const)
  simpa only [Function.comp_def, map_sub, map_one, map_pow, map_X,
    f, qEulerProduct_eq_expand k hk, map_expand, pow_mul, expand_X,
    map_pow, map_sub, map_one] using h
private lemma norm_f_one (w : ℂ) (hw : w ^ 2 + w + 1 = 0) (hw3 : w ^ 3 = 1) :
    f 1 * rescale w (f 1) * rescale (w ^ 2) (f 1) * f 9 = f 3 ^ 4 := by
  have hs (a : ℂ) : Continuous (rescale a : ℂ⟦X⟧ → ℂ⟦X⟧) :=
    continuous_coeffwise ℂ ℂ _ fun n ↦ by
      simp only [coeff_rescale]
      exact continuous_const.mul (WithPiTopology.continuous_coeff ℂ n)
  have h1 := (prod_f 1 one_ne_zero).tendsto_prod_nat
  have hw1 := ((prod_f 1 one_ne_zero).map (rescale w) (hs w)).tendsto_prod_nat
  have hw2 := ((prod_f 1 one_ne_zero).map (rescale (w ^ 2)) (hs (w ^ 2))).tendsto_prod_nat
  have h3 := (prod_f 3 (by decide)).tendsto_prod_nat
  have h9 := (prod_f 9 (by decide)).tendsto_prod_nat
  have hn : Tendsto (fun n : ℕ ↦ 3 * n) atTop atTop := by
    exact tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun n hn ↦ by omega⟩
  have hC : (C w : ℂ⟦X⟧) ^ 2 + C w + 1 = 0 := by
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg C hw
  have hC3 : (C w : ℂ⟦X⟧) ^ 3 = 1 := by
    simpa only [map_pow, map_one] using congrArg C hw3
  have hL := (((h1.comp hn).mul (hw1.comp hn)).mul (hw2.comp hn)).mul h9
  have hR := (h3.comp hn).mul (h3.pow 3)
  have he (n : ℕ) := finite_norm ℂ⟦X⟧ X (C w) hC hC3 n
  apply tendsto_nhds_unique hL
  convert hR using 1
  · funext n
    simpa only [truncatedProduct, Function.comp_apply, one_mul, one_pow, rescale_X,
      map_sub, map_one, map_pow, pow_mul] using he n
  · ring_nf
private lemma rescale_f (w : ℂ) (hw : w ^ 3 = 1) (k : ℕ) (hk : k ≠ 0) :
    rescale w (f (3 * k)) = f (3 * k) := by
  ext n
  rw [coeff_rescale]
  dsimp only [f]
  rw [coeff_map, qEulerProduct_eq_expand (3 * k) (Nat.mul_ne_zero (by decide) hk), coeff_expand]
  by_cases hd : 3 * k ∣ n
  · obtain ⟨m, rfl⟩ := hd
    simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left m (by omega : 0 < 3 * k)]
    rw [Nat.mul_assoc, pow_mul, hw, one_pow, one_mul]
  · simp only [ite_eq_right hd, map_zero, mul_zero]
private lemma rescale_expand (w : ℂ) (k : ℕ) (hk : k ≠ 0) (F : ℂ⟦X⟧) :
    rescale w (expand k hk F) = expand k hk (rescale (w ^ k) F) := by
  ext n
  by_cases hd : k ∣ n
  · obtain ⟨m, rfl⟩ := hd
    simp only [coeff_rescale, coeff_expand_mul, pow_mul]
  · simp only [coeff_rescale, coeff_expand, ite_eq_right hd, mul_zero]
private lemma expand_f (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    expand a ha (f b) = f (a * b) := by
  simp only [f, ← map_expand, expand_qEulerProduct a b ha hb]

private lemma polynomial (R : Type*) [CommRing R] (a b c r : R)
    (hr : r ^ 2 + r + 1 = 0) (hr3 : r ^ 3 = 1) (hb : b ^ 2 = a * c) :
    (a - r * b - 2 * r ^ 2 * c) * (a - r ^ 2 * b - 2 * (r ^ 2) ^ 2 * c) =
      a ^ 2 + a * b + 3 * b ^ 2 - 2 * b * c + 4 * c ^ 2 := by
  have h2 : r ^ 2 = -r - 1 := by linear_combination hr
  have h4 : r ^ 4 = r := by rw [show 4 = 3 + 1 by rfl, pow_add, hr3, pow_one, one_mul]
  have h5 : r ^ 5 = r ^ 2 := by rw [show 5 = 3 + 2 by rfl, pow_add, hr3, one_mul]
  have h6 : r ^ 6 = 1 := by rw [show 6 = 3 * 2 by rfl, pow_mul, hr3, one_pow]
  ring_nf
  simp only [h6, h5, h4, hr3, h2]
  linear_combination -2 * hb
private lemma main :
    f 3 ^ 6 * f 6 ^ 6 * f 9 ^ 3 * f 18 ^ 3 =
      f 1 * f 2 * f 6 ^ 4 * f 9 ^ 12
      + X * f 1 * f 2 * f 3 * f 6 ^ 3 * f 9 ^ 9 * f 18 ^ 3
      + 3 * X ^ 2 * f 1 * f 2 * f 3 ^ 2 * f 6 ^ 2 * f 9 ^ 6 * f 18 ^ 6
      - 2 * X ^ 3 * f 1 * f 2 * f 3 ^ 3 * f 6 * f 9 ^ 3 * f 18 ^ 9
      + 4 * X ^ 4 * f 1 * f 2 * f 3 ^ 4 * f 18 ^ 12 := by
  have hu (k : ℕ) (hk : 1 ≤ k) : IsUnit (f k) := by
    apply IsUnit.map (PowerSeries.map (Int.castRingHom ℂ))
    exact isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_qEulerProduct hk]; exact isUnit_one)
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hp : IsPrimitiveRoot w 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hw : w ^ 2 + w + 1 = 0 := by
    simpa only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one,
      add_comm, add_left_comm, add_assoc] using hp.geom_sum_eq_zero (by decide)
  have hw3 : w ^ 3 = 1 := hp.pow_eq_one
  have hw23 : (w ^ 2) ^ 3 = 1 := by rw [← pow_mul, Nat.mul_comm 2 3, pow_mul, hw3, one_pow]
  have hw4 : w ^ 4 = w := by rw [show 4 = 3 + 1 by rfl, pow_add, hw3, pow_one, one_mul]
  have hw2 : (w ^ 2) ^ 2 + w ^ 2 + 1 = 0 := by
    rw [← pow_mul, hw4]
    linear_combination hw
  let P := f 1 * f 2
  let D := f 3 * f 6 * f 9 ^ 2 * f 18 ^ 2
  let A := f 6 ^ 2 * f 9 ^ 6
  let B := X * f 3 * f 6 * f 9 ^ 3 * f 18 ^ 3
  let C₀ := X ^ 2 * f 3 ^ 2 * f 18 ^ 6
  have hP : P * D = A - B - 2 * C₀ := by
    have h1 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) qEulerProduct_sq_div_three_dissection
    have h2 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) f2_sq_div_f1_dissection
    have heq (k : ℕ) : PowerSeries.map (Int.castRingHom ℂ) (qEulerProduct k) = f k := rfl
    simp only [map_mul, map_pow, map_sub, map_add, map_X, map_ofNat, heq] at h1 h2
    apply ((hu 1 (by decide)).mul (hu 2 (by decide))).mul_left_cancel
    dsimp only [P, D, A, B, C₀]
    linear_combination
      (f 2 ^ 2 * f 3 * f 9 * f 18) * h1 +
      (f 2 * f 6 * f 9 ^ 3 - 2 * X * f 2 * f 3 * f 18 ^ 3) * h2
  have hPw := congrArg (rescale w) hP
  have hPw2 := congrArg (rescale (w ^ 2)) hP
  dsimp only [D, A, B, C₀] at hPw hPw2
  simp only [map_mul, map_pow, map_sub, map_ofNat, rescale_X,
    rescale_f w hw3 1 (by decide), rescale_f w hw3 2 (by decide),
    rescale_f w hw3 3 (by decide), rescale_f w hw3 6 (by decide), Nat.reduceMul] at hPw
  simp only [map_mul, map_pow, map_sub, map_ofNat, rescale_X,
    rescale_f (w ^ 2) hw23 1 (by decide), rescale_f (w ^ 2) hw23 2 (by decide),
    rescale_f (w ^ 2) hw23 3 (by decide), rescale_f (w ^ 2) hw23 6 (by decide),
    Nat.reduceMul] at hPw2
  have hpoly := polynomial ℂ⟦X⟧ A B C₀ (C w)
    (by simpa only [map_add, map_pow, map_one, map_zero] using congrArg C hw)
    (by simpa only [map_pow, map_one] using congrArg C hw3) (by dsimp [A, B, C₀]; ring)
  have hT : rescale w P * rescale (w ^ 2) P * D ^ 2 =
      A ^ 2 + A * B + 3 * B ^ 2 - 2 * B * C₀ + 4 * C₀ ^ 2 := by
    have h := congrArg₂ (fun a b : ℂ⟦X⟧ ↦ a * b) hPw hPw2
    dsimp only [A, B, C₀] at hpoly ⊢
    linear_combination h + hpoly
  have hN1 := norm_f_one w hw hw3
  have hN2 := congrArg (expand 2 (by decide : (2 : ℕ) ≠ 0)) (norm_f_one (w ^ 2) hw2 hw23)
  have hr1 : rescale w (f 2) = expand 2 (by decide) (rescale (w ^ 2) (f 1)) := by
    rw [← expand_f 2 1 (by decide) one_ne_zero]
    exact rescale_expand w 2 (by decide) (f 1)
  have hr2 : rescale (w ^ 2) (f 2) =
      expand 2 (by decide) (rescale ((w ^ 2) ^ 2) (f 1)) := by
    rw [← expand_f 2 1 (by decide) one_ne_zero]
    exact rescale_expand (w ^ 2) 2 (by decide) (f 1)
  simp only [map_mul, map_pow, expand_f 2 1 (by decide) one_ne_zero,
    expand_f 2 9 (by decide) (by decide), expand_f 2 3 (by decide) (by decide),
    ← hr1, ← hr2, Nat.reduceMul] at hN2
  have hN : P * rescale w P * rescale (w ^ 2) P * (f 9 * f 18) = f 3 ^ 4 * f 6 ^ 4 := by
    have h := congrArg₂ (fun a b : ℂ⟦X⟧ ↦ a * b) hN1 hN2
    dsimp only [P]
    simp only [map_mul]
    linear_combination h
  apply ((hu 9 (by decide)).mul (hu 18 (by decide))).mul_right_cancel
  dsimp only [P, D, A, B, C₀] at hT hN
  linear_combination
    f 1 * f 2 * f 9 * f 18 * hT -
    f 3 ^ 2 * f 6 ^ 2 * f 9 ^ 4 * f 18 ^ 4 * hN

@[expose] public section

local notation "𝔣" => qEulerProduct

/-- **3-dissection of $1 / (f_1 f_2)$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the
Euler products in $\mathbb{Z}[[q]]$. Then
$f_3^6 f_6^6 f_9^3 f_{18}^3 = f_1 f_2 f_6^4 f_9^{12} + q f_1 f_2 f_3 f_6^3 f_9^9 f_{18}^3 +
3 q^2 f_1 f_2 f_3^2 f_6^2 f_9^6 f_{18}^6 - 2 q^3 f_1 f_2 f_3^3 f_6 f_9^3 f_{18}^9 +
4 q^4 f_1 f_2 f_3^4 f_{18}^{12}$.

Since each $f_k$ with $k \ge 1$ has constant term $1$, dividing both sides by
$f_1 f_2 f_3^6 f_6^6 f_9^3 f_{18}^3$ shows that this is equivalent to
$1 / (f_1 f_2) = f_9^9 / (f_3^6 f_6^2 f_{18}^3) + q f_9^6 / (f_3^5 f_6^3) +
3 q^2 f_9^3 f_{18}^3 / (f_3^4 f_6^4) - 2 q^3 f_{18}^6 / (f_3^3 f_6^5) +
4 q^4 f_{18}^9 / (f_3^2 f_6^6 f_9^3)$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 9 (`jis-2024-24.4.7-lem-9`). -/
public theorem one_div_f1_f2_dissection :
    𝔣 3 ^ 6 * 𝔣 6 ^ 6 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3 =
      𝔣 1 * 𝔣 2 * 𝔣 6 ^ 4 * 𝔣 9 ^ 12
      + X * 𝔣 1 * 𝔣 2 * 𝔣 3 * 𝔣 6 ^ 3 * 𝔣 9 ^ 9 * 𝔣 18 ^ 3
      + 3 * X ^ 2 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 * 𝔣 18 ^ 6
      - 2 * X ^ 3 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 * 𝔣 9 ^ 3 * 𝔣 18 ^ 9
      + 4 * X ^ 4 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 4 * 𝔣 18 ^ 12
    := by
  apply map_injective (Int.castRingHom ℂ) Int.cast_injective
  simpa only [map_mul, map_pow, map_add, map_sub, map_X, map_ofNat, f] using main


end

end MetaMathlibExt
