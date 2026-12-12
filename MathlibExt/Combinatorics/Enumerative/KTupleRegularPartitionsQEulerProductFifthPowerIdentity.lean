/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.GaussThetaEulerProduct
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.FrobeniusPartitionsFourRepetitionsComplete

/-!
# A fifth-power Euler product identity

The Euler products `f_k = ∏_{i ≥ 1} (1 - q^{k i})` satisfy
`f_1^5 = f_2^2 ∑_{m ∈ ℤ} (6m + 1) q^{m(3m+1)/2}`. The bilateral sum is encoded by
`boundedBilateralSeries`; the identity is read off from its form with explicit coefficients,
`qEulerProduct_one_pow_five_eq_mul_mk`, by comparing coefficients. The proof is derived here.

## References

* Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
  and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Lemma 3,
  equation f15/f22, the source of the statement.
* The proof uses `qEulerProduct_one_pow_five_eq_mul_mk` from
  `MathlibExt.Combinatorics.Enumerative.Partition.FrobeniusPartitionsFourRepetitionsComplete`.
-/

open PowerSeries

namespace MetaMathlibExt

namespace qEulerProduct_fifth_power_identity

private lemma pentagonal_injective {j k : ℤ} (h : j * (3 * j + 1) = k * (3 * k + 1)) :
    j = k := by
  have h' : (j - k) * (3 * (j + k) + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h₁ | h₁ <;> omega

private lemma two_dvd_pentagonal (m : ℤ) : 2 ∣ m * (3 * m + 1) := by
  rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨r * (6 * r + 1), by ring⟩
  · exact ⟨(2 * r + 1) * (3 * r + 2), by ring⟩

private lemma half_pentagonal_eq_iff (m : ℤ) (n : ℕ) :
    m * (3 * m + 1) / 2 = (n : ℤ) ↔ m * (3 * m + 1) = 2 * (n : ℤ) := by
  obtain ⟨c, hc⟩ := two_dvd_pentagonal m
  rw [hc]
  omega

private lemma mem_window {m : ℤ} {n : ℕ} (h : m * (3 * m + 1) = 2 * (n : ℤ)) :
    m ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1) := by
  rw [Finset.mem_Icc]
  rcases le_or_gt 0 m with hm | hm
  · constructor <;> nlinarith
  · constructor <;> nlinarith

open scoped Classical in
private lemma coeff_eq (n : ℕ) :
    (if h : ∃ k : ℤ, k * (3 * k + 1) = 2 * (n : ℤ) then 6 * h.choose + 1 else 0) =
      ∑ m ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
        if m * (3 * m + 1) / 2 = (n : ℤ) then 6 * m + 1 else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem h.choose (mem_window h.choose_spec)]
    · rw [ite_eq_left ((half_pentagonal_eq_iff _ _).mpr h.choose_spec)]
    · intro m _ hm
      refine ite_eq_right fun hm' => ?_
      exact hm (pentagonal_injective
        (((half_pentagonal_eq_iff _ _).mp hm').trans h.choose_spec.symm))
  · symm
    apply Finset.sum_eq_zero
    intro m _
    refine ite_eq_right fun hm' => ?_
    exact h ⟨m, (half_pentagonal_eq_iff _ _).mp hm'⟩

end qEulerProduct_fifth_power_identity

open qEulerProduct_fifth_power_identity

@[expose] public section

/--
**A fifth-power Euler product identity.** Write $f_k = \prod_{i \ge 1} (1 - q^{ki})$ for the
Euler products, as integer power series in $q$. Then
$$f_1^5 = f_2^2 \sum_{m \in \mathbb{Z}} (6m + 1)\, q^{m(3m+1)/2}.$$
This is the identity $f_1^5 / f_2^2 = \sum_{m \in \mathbb{Z}} (6m + 1)\, q^{m(3m+1)/2}$ with the
denominator cleared. The coefficient of $q^n$ in the sum is computed over the integers $m$ with
$|m| \le n + 1$, which include every solution of $m(3m+1)/2 = n$.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Lemma 3, equation
f15/f22.
-/
public theorem qEulerProduct_fifth_power_identity :
    qEulerProduct 1 ^ 5 = qEulerProduct 2 ^ 2 * boundedBilateralSeries
      (fun m => m * (3 * m + 1) / 2) (fun m => 6 * m + 1) := by
  rw [qEulerProduct_one_pow_five_eq_mul_mk]
  congr 1
  ext n
  rw [coeff_mk, coeff_boundedBilateralSeries]
  exact coeff_eq n

end

end MetaMathlibExt
