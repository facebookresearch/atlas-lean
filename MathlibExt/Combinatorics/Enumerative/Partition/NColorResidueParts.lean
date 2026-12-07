/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts

/-!
# Generating functions for residue-class and odd parts of n-color partitions

Select the sizes in a nonzero residue class in the marked-size identity and reindex by
that arithmetic progression. Odd sizes are the class of `1` modulo `2`.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  INTEGERS 25 (2025), Article A94, Theorem 5 (p. 6) and Theorem 7 (p. 7).
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

/-- **Generating function for parts in a residue class over n-color partitions.** Let $r$ and
$k$ be natural numbers with $0 < k < r$, and for $i \ge 0$ let $C(k \bmod r, i)$ be the total
number of parts of size congruent to $k$ modulo $r$, counted with multiplicity, over the
$n$-color partitions of $i$. Then in the ring $\mathbb{Q}[[q]]$ of formal power series, with
infinite sums and products taken coefficientwise,
$$
\sum_{m \ge 0} \frac{(rm+k)\,q^{rm+k}}{1 - q^{rm+k}} =
\prod_{m \ge 1} (1 - q^m)^m \sum_{i \ge 0} C(k \bmod r, i)\, q^i.
$$

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Theorem 7 (`integers-2025-A94-thm-7`). -/
public theorem nColor_partsModEq_generatingFunction (r k : ℕ) (hk : 0 < k) (hkr : k < r) :
    ∑' m : ℕ, ((r * m + k : ℕ) : ℚ⟦X⟧) * X ^ (r * m + k) * (1 - X ^ (r * m + k))⁻¹ =
      (∏' m : ℕ, (1 - X ^ (m + 1)) ^ (m + 1) : ℚ⟦X⟧) *
        PowerSeries.mk fun n =>
          ((∑ s ∈ nColorPartitions n, (s.filter fun p => p.1 % r = k).card : ℕ) : ℚ) := by
  let index (m : ℕ) := r * m + (k - 1)
  have hindex (m : ℕ) : index m + 1 = r * m + k := by
    dsimp [index]
    omega
  have hinj : Function.Injective index := by
    intro m n h
    have heq : r * m = r * n := Nat.add_right_cancel h
    exact Nat.mul_left_cancel (hk.trans hkr) heq
  let f (i : ℕ) : ℚ⟦X⟧ := if (i + 1) % r = k then
    ((i + 1 : ℕ) : ℚ⟦X⟧) * X ^ (i + 1) * (1 - X ^ (i + 1))⁻¹ else 0
  have hsupp : Function.support f ⊆ Set.range index := by
    intro i hi
    have hm : (i + 1) % r = k := by
      by_contra h
      exact (Function.mem_support.mp hi) (by simp [f, h])
    refine ⟨(i + 1) / r, ?_⟩
    have hd := Nat.mod_add_div (i + 1) r
    rw [hm] at hd
    dsimp [index]
    omega
  calc
    _ = ∑' m, f (index m) := by
      apply tsum_congr
      intro m
      dsimp only [f]
      simp only [hindex, Nat.mul_add_mod, Nat.mod_eq_of_lt hkr, ↓reduceIte]
    _ = ∑' i, f i := hinj.tsum_eq hsupp
    _ = _ := nColor_partsFilter_generatingFunction (fun i => i % r = k)

/-- **Generating function for the number of odd parts in n-color partitions.** For $i \ge 0$ let
$A_o(i)$ be the total number of odd parts (parts of odd size, counted with multiplicity) over the
$n$-color partitions of $i$. Then in the ring $\mathbb{Q}[[q]]$ of formal power series, with
infinite sums and products taken coefficientwise,
$$
\sum_{m \ge 0} \frac{(2m+1)\,q^{2m+1}}{1 - q^{2m+1}} =
\prod_{m \ge 1} (1 - q^m)^m \sum_{i \ge 0} A_o(i)\, q^i.
$$

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Theorem 5 (`integers-2025-A94-thm-5`). -/
public theorem nColor_oddParts_generatingFunction :
    ∑' m : ℕ, ((2 * m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (2 * m + 1) * (1 - X ^ (2 * m + 1))⁻¹ =
      (∏' m : ℕ, (1 - X ^ (m + 1)) ^ (m + 1) : ℚ⟦X⟧) *
        PowerSeries.mk fun n =>
          ((∑ s ∈ nColorPartitions n, (s.filter fun p => Odd p.1).card : ℕ) : ℚ) := by
  simpa only [Nat.odd_iff] using
    nColor_partsModEq_generatingFunction 2 1 (by decide) (by decide)

end MetaMathlibExt
