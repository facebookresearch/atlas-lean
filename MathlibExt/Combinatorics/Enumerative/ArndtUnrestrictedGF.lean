/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ArndtRestrictedPairs

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# The unrestricted Arndt generating function

An Arndt composition has positive parts and a descent from each odd-indexed part to the
next part, when it exists. We specialize the restricted pair decomposition to positive
parts, count descending pairs by their smaller entry, and clear the two geometric
denominators in the bivariate series by coefficient identities over `ℤ[y]`.

## References

- Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt Compositions
  with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer Sequences 28
  (2025), Article 25.3.6, pp. 1–20, Theorem 9, p. 10 (rational form on p. 3).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Ramirez/ramirez19.pdf
- Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions Approach*,
  INTEGERS 24 (2024), Article A35, pp. 1–18, Theorem 1, p. 3 (the original rational form).
  https://math.colgate.edu/~integers/y35/y35.pdf
-/

namespace MetaMathlibExt

open Finset PowerSeries

private theorem card_descending_positive_pairs (n : ℕ) :
    (((range n) ×ˢ (range n)).filter fun ij =>
      ij.2 < ij.1 ∧ 0 < ij.1 ∧ 0 < ij.2 ∧ ij.1 + ij.2 = n).card = (n - 1) / 2 := by
  rw [← show (Icc 1 ((n - 1) / 2)).card = (n - 1) / 2 by simp [Nat.card_Icc]]
  apply card_nbij' Prod.snd (fun b => (n - b, b))
  · rintro ⟨a, b⟩ h
    simp only [mem_coe, mem_filter, mem_product, mem_range, mem_Icc] at h ⊢
    omega
  · intro b h
    simp only [mem_coe, mem_Icc, mem_filter, mem_product, mem_range] at h ⊢
    omega
  · rintro ⟨a, b⟩ h
    simp only [mem_coe, mem_filter, mem_product, mem_range] at h
    exact Prod.ext (show n - b = a by omega) rfl
  · intro b _
    rfl

/-- **Generating function of all Arndt compositions.** Let $A(x, y)$ be the formal power series
in $x$ over $\mathbb{Z}[y]$ whose coefficient of $x^n y^k$ is the number of Arndt compositions of
$n$ with $k$ parts. Then
$$A(x, y) \left((1 - x)(1 - x^2) - y^2 x^3\right) = (1 - x + xy)(1 - x^2).$$

Equivalently, $A(x, y) = (1 + xy/(1 - x)) \sum_{m \ge 0} y^{2m} x^{3m} / (x; x)_2^m$ with
$(x; x)_2 = (1 - x)(1 - x^2)$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Theorem 9 (`jis-2025-25.3.6-thm-9`). -/
public theorem arndtGF_univ_mul :
    arndtGF (fun _ => True) *
        ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) -
          PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ 3) =
      (1 - PowerSeries.X + PowerSeries.C Polynomial.X * PowerSeries.X) *
        (1 - PowerSeries.X ^ 2) := by
  let P := mk fun i => if 0 < i then (1 : Polynomial ℤ) else 0
  let Q := mk fun n => ((((range n) ×ˢ (range n)).filter fun ij =>
    ij.2 < ij.1 ∧ 0 < ij.1 ∧ 0 < ij.2 ∧ ij.1 + ij.2 = n).card : Polynomial ℤ)
  have hGF : arndtGF (fun i => 0 < i) = arndtGF (fun _ => True) := by
    ext n : 1
    simp [coeff_arndtGF, arndtCompositionCount]
  have h := arndtGF_mul_one_sub_pairs (fun i => 0 < i) (by simp)
  change arndtGF (fun i => 0 < i) * (1 - C (Polynomial.X ^ 2) * Q) = 1 + C Polynomial.X * P at h
  rw [hGF] at h
  have hp : P * (1 - X) = X := by
    ext n : 1
    have hshift : coeff n (P * X) = if 1 ≤ n then coeff (n - 1) P else 0 := by
      simpa only [pow_one] using coeff_mul_X_pow' P 1 n
    rw [mul_sub, mul_one, map_sub, hshift]
    rcases n with _ | _ | n <;> simp [P, coeff_X]
  have hq : Q * (1 - X ^ 2) = P * X ^ 2 := by
    ext n : 1
    simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', P, Q, coeff_mk,
      card_descending_positive_pairs]
    rcases n with _ | _ | _ | n
    · norm_num
    · norm_num
    · norm_num
    · have hd : (n + 2) / 2 = n / 2 + 1 := by omega
      simp [show 2 ≤ n + 3 by omega, show n + 3 - 2 = n + 1 by omega, hd]
  have hclear : Q * ((1 - X) * (1 - X ^ 2)) = X ^ 3 := calc
    _ = (Q * (1 - X ^ 2)) * (1 - X) := by ring
    _ = (P * (1 - X)) * X ^ 2 := by rw [hq]; ring
    _ = X ^ 3 := by rw [hp]; ring
  calc
    _ = (arndtGF (fun _ => True) * (1 - C (Polynomial.X ^ 2) * Q)) *
          ((1 - X) * (1 - X ^ 2)) := by
      rw [← hclear]
      ring
    _ = (1 + C Polynomial.X * P) * ((1 - X) * (1 - X ^ 2)) := by rw [h]
    _ = (1 - X) * (1 - X ^ 2) + C Polynomial.X * (P * (1 - X)) * (1 - X ^ 2) := by ring
    _ = _ := by rw [hp]; ring

end MetaMathlibExt
