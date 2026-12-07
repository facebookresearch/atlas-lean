/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection

/-!
# A signed Euler product identity

Substituting `-X` into the first Euler product and multiplying by the first and fourth
Euler products gives the cube of the second Euler product. The same substitution in the
2-dissection of `f₁ * f₃` gives the 2-dissection of its reciprocal after clearing denominators.

## References

* Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
  and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, pp. 1–10,
  Lemma 4, Equation (9) (p. 5).
* Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
  Majumdar, Sangale, and Srinivas on (ℓ, k)-regular Partitions*, Journal of Integer Sequences
  28 (2025), Article 25.6.1, pp. 1–12, Lemma 11 (p. 5).
* Nayandeep Deka Baruah and Kanan Kumari Ojah, *Partitions with designated summands in which all
  parts are odd*, INTEGERS 15 (2015), Article A9, pp. 1–16, Lemma 2.2, Equation (44) (p. 6),
  the source of Lemma 11.
* The reciprocal dissection uses `f1_mul_f3_two_dissection` from
  `MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection`.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

namespace rescale_neg_one_qEulerProduct_identity

private theorem multipliable_factors (e : ℕ → ℕ) (he : ∀ n, n ≤ e n) :
    Multipliable (fun n ↦ (1 : ℤ⟦X⟧) - X ^ e n) := by
  simp_rw [sub_eq_add_neg]
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  simp only [order_neg, order_X_pow]
  exact ENat.tendsto_natCast_nhds_top.comp (Filter.tendsto_atTop_mono he Filter.tendsto_id)

private theorem hasProd_first :
    HasProd (fun n : ℕ ↦ (1 : ℤ⟦X⟧) - X ^ (n + 1)) (qEulerProduct 1) := by
  simpa only [qEulerProduct, one_mul] using (WithPiTopology.multipliable_one_sub_X_pow ℤ).hasProd

private theorem hasProd_signed :
    HasProd (fun n : ℕ ↦ (1 : ℤ⟦X⟧) - (-X) ^ (n + 1)) (rescale (-1) (qEulerProduct 1)) := by
  have hcont : Continuous (rescale (-1 : ℤ)) := by
    refine continuous_iff_continuousAt.mpr fun f ↦
      (WithPiTopology.tendsto_iff_coeff_tendsto ℤ _ _ _).mpr fun d ↦ ?_
    simp only [coeff_rescale]
    exact (continuous_const.mul (WithPiTopology.continuous_coeff ℤ d)).continuousAt
  simpa only [Function.comp_def, map_sub, map_one, map_pow, rescale_neg_one_X] using
    hasProd_first.map (rescale (-1 : ℤ)) hcont

end rescale_neg_one_qEulerProduct_identity

open rescale_neg_one_qEulerProduct_identity

/--
**A signed Euler product identity.** Write $f_k = \prod_{i \ge 1} (1 - q^{ki})$ for the Euler
products, as integer power series in $q$, and let $(-q;-q)_\infty = \prod_{i \ge 1} (1 - (-q)^i)$
be $f_1$ with $q$ replaced by $-q$. Then
$$(-q;-q)_\infty \, f_1 f_4 = f_2^3.$$
This is the identity $(-q;-q)_\infty = f_2^3 / (f_1 f_4)$ with the denominator cleared.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Lemma 4, equation
f1-q.
-/
public theorem rescale_neg_one_qEulerProduct_identity :
    PowerSeries.rescale (-1) (qEulerProduct 1) * qEulerProduct 1 * qEulerProduct 4 =
      qEulerProduct 2 ^ 3 := by
  let oddProduct := ∏' n : ℕ, ((1 : ℤ⟦X⟧) - X ^ (2 * (2 * n + 1)))
  have hOdd : HasProd (fun n : ℕ ↦ (1 : ℤ⟦X⟧) - X ^ (2 * (2 * n + 1))) oddProduct :=
    (multipliable_factors _ (by intro n; omega)).hasProd
  have h₂ : HasProd (fun n : ℕ ↦ (1 : ℤ⟦X⟧) - X ^ (2 * (n + 1))) (qEulerProduct 2) :=
    (multipliable_factors _ (by intro n; omega)).hasProd
  have h₄ : HasProd (fun n : ℕ ↦ (1 : ℤ⟦X⟧) - X ^ (4 * (n + 1))) (qEulerProduct 4) :=
    (multipliable_factors _ (by intro n; omega)).hasProd
  -- The exponents in the second Euler product are either 2 or 0 modulo 4.
  have hsplit : oddProduct * qEulerProduct 4 = qEulerProduct 2 :=
    (hOdd.even_mul_odd (f := fun n : ℕ ↦ (1 : ℤ⟦X⟧) - X ^ (2 * (n + 1)))
      (h₄.congr_fun fun n ↦ by ring_nf)).unique h₂
  -- Pair the signed and unsigned factors before splitting by parity.
  have hpair : oddProduct * qEulerProduct 2 ^ 2 = rescale (-1) (qEulerProduct 1) *
      qEulerProduct 1 := by
    apply HasProd.unique _ (hasProd_signed.mul hasProd_first)
    apply HasProd.even_mul_odd
    · apply hOdd.congr_fun
      intro n
      rw [(odd_two_mul_add_one n).neg_pow]
      ring
    · apply (h₂.pow 2).congr_fun
      intro n
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, (even_two_mul _).neg_pow]
      ring
  calc
    _ = (oddProduct * qEulerProduct 4) * qEulerProduct 2 ^ 2 := by rw [← hpair]; ring
    _ = _ := by rw [hsplit]; ring

private theorem rescale_expand_apply (a : ℤ) (k : ℕ) (hk : k ≠ 0) (F : ℤ⟦X⟧) :
    rescale a (expand k hk F) = expand k hk (rescale (a ^ k) F) := by
  ext n
  by_cases h : k ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_rescale, coeff_expand_mul, coeff_expand_mul, coeff_rescale, pow_mul]
  · rw [coeff_rescale, coeff_expand_of_not_dvd _ _ _ h, coeff_expand_of_not_dvd _ _ _ h, mul_zero]

local notation "𝔣" => qEulerProduct

/-- **The 2-dissection of $1/(f_1 f_3)$.** Write $f_k = (q^k; q^k)_\infty$ for the Euler
products. In the ring of integer power series in $q$,
$$
f_2^4 f_4 f_6^4 f_8^2 f_{12} f_{24}^2 =
f_1 f_3 f_2^2 f_8^4 f_{12}^6 + q f_1 f_3 f_4^6 f_6^2 f_{24}^4.
$$
Since each $f_k$ with $k \ge 1$ has constant term $1$ and is therefore invertible, this is the
identity $1 / (f_1 f_3) = f_8^2 f_{12}^5 / (f_2^2 f_4 f_6^4 f_{24}^2) +
q f_4^5 f_{24}^2 / (f_2^4 f_6^2 f_8^2 f_{12})$ with both sides multiplied by
$f_1 f_3 f_2^4 f_4 f_6^4 f_8^2 f_{12} f_{24}^2$.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Lemma 11 (`jis-2025-25.6.1-lem-11`). -/
public theorem one_div_f1_f3_two_dissection :
    𝔣 2 ^ 4 * 𝔣 4 * 𝔣 6 ^ 4 * 𝔣 8 ^ 2 * 𝔣 12 * 𝔣 24 ^ 2 =
      𝔣 1 * 𝔣 3 * 𝔣 2 ^ 2 * 𝔣 8 ^ 4 * 𝔣 12 ^ 6 +
        X * 𝔣 1 * 𝔣 3 * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4 := by
  have hEven (k : ℕ) (hk : k ≠ 0) (he : Even k) : rescale (-1) (𝔣 k) = 𝔣 k := by
    rw [qEulerProduct_eq_expand k hk, rescale_expand_apply, he.neg_one_pow, rescale_one,
      RingHom.id_apply]
  have hExpand (k : ℕ) (hk : k ≠ 0) : expand 3 (by decide) (𝔣 k) = 𝔣 (3 * k) := by
    rw [qEulerProduct_eq_expand k hk, qEulerProduct_eq_expand (3 * k) (by omega),
      expand_mul 3 (by decide) k hk]
  have hThree : rescale (-1) (𝔣 3) * 𝔣 3 * 𝔣 12 = 𝔣 6 ^ 3 := by
    have h := congrArg (expand 3 (by decide)) rescale_neg_one_qEulerProduct_identity
    rw [map_mul, map_mul, map_pow, ← show (-1 : ℤ) ^ (3 : ℕ) = -1 by decide,
      ← rescale_expand_apply, hExpand 1 one_ne_zero, hExpand 4 (by decide),
      hExpand 2 two_ne_zero] at h
    exact h
  have hSigned := congrArg (rescale (-1 : ℤ)) f1_mul_f3_two_dissection
  simp only [map_mul, map_pow, map_sub, rescale_neg_one_X,
    hEven 2 (by decide) (by decide), hEven 4 (by decide) (by decide),
    hEven 6 (by decide) (by decide), hEven 8 (by decide) (by decide),
    hEven 12 (by decide) (by decide), hEven 24 (by decide) (by decide),
    neg_mul, sub_neg_eq_add] at hSigned
  calc
    _ = (rescale (-1) (𝔣 1) * 𝔣 1 * 𝔣 4) * (rescale (-1) (𝔣 3) * 𝔣 3 * 𝔣 12) *
        𝔣 2 * 𝔣 4 * 𝔣 6 * 𝔣 8 ^ 2 * 𝔣 12 * 𝔣 24 ^ 2 := by
      rw [rescale_neg_one_qEulerProduct_identity, hThree]
      ring
    _ = 𝔣 1 * 𝔣 3 * (rescale (-1) (𝔣 1) * rescale (-1) (𝔣 3) * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 6 *
        𝔣 8 ^ 2 * 𝔣 12 ^ 2 * 𝔣 24 ^ 2) := by ring
    _ = _ := by rw [hSigned]; ring

end MetaMathlibExt
