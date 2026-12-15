/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A mixing inequality for vectors

`SpectralExpander.abs_indicator_dotProduct_mulVec_sub_le` is the expander mixing lemma for two
indicator vectors. This file proves a one-sided bound for the bilinear form of a matrix on
arbitrary vectors.

* `SpectralExpander.dotProduct_mulVec_le_of_isSpectralBound`: if every row of `A` sums to `d` and
  `‖A x‖ ≤ c ‖x‖` for every `x` with entries summing to zero, where `c > 0`, then for all vectors
  `x y : V → ℝ`,
  $x \cdot A y \le d (\sum x)(\sum y) / |V| + c (x \cdot x + y \cdot y) / 2$.

## References

* N. Alon and F. R. K. Chung, *Explicit construction of linear sized tolerant networks*,
  Discrete Mathematics 72 (1988), 15-19 (the expander mixing lemma).
-/

open Finset Matrix

namespace MathlibExt.Combinatorics.SpectralExpander

variable {V : Type*} [Fintype V]

/-- **Mixing inequality for vectors.** Let $V$ be a nonempty finite set, $d \in \mathbb{R}$, $c > 0$
and $A$ a real matrix indexed by $V \times V$ whose rows all sum to $d$, such that
$\lVert A x \rVert \le c \lVert x \rVert$ (Euclidean norms) for every $x : V \to \mathbb{R}$ with
$\sum_{i \in V} x_i = 0$. Then for all $x, y : V \to \mathbb{R}$,

$$x \cdot A y \le \frac{d}{|V|} \Bigl(\sum_{i \in V} x_i\Bigr) \Bigl(\sum_{i \in V} y_i\Bigr)
+ \frac{c}{2} (x \cdot x + y \cdot y).$$ -/
theorem dotProduct_mulVec_le_of_isSpectralBound [Nonempty V] {A : Matrix V V ℝ} {d c : ℝ}
    (hc : 0 < c) (hrow : A *ᵥ (1 : V → ℝ) = d • (1 : V → ℝ)) (hb : IsSpectralBound A c)
    (x y : V → ℝ) :
    x ⬝ᵥ (A *ᵥ y) ≤
      d * (∑ i, x i) * (∑ i, y i) / Fintype.card V + c * (x ⬝ᵥ x + y ⬝ᵥ y) / 2 := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set m := (∑ i, y i) / Fintype.card V with hm
  set y' : V → ℝ := y - m • (1 : V → ℝ) with hy'
  have hsum : ∑ i, y' i = 0 := by
    simp only [hy', Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hm]
    field_simp
    ring
  have hsplit : A *ᵥ y = A *ᵥ y' + (m * d) • (1 : V → ℝ) := by
    rw [hy', mulVec_sub, mulVec_smul, hrow, smul_smul, sub_add_cancel]
  have hvar : y' ⬝ᵥ y' ≤ y ⬝ᵥ y := by
    have e : y' ⬝ᵥ y' = y ⬝ᵥ y - Fintype.card V * m ^ 2 := by
      have hy : ∑ i, y i = Fintype.card V * m := by rw [hm]; field_simp
      simp only [hy', dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one]
      simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, hy, sum_const,
        card_univ, nsmul_eq_mul]
      ring
    rw [e]
    nlinarith [sq_nonneg m]
  set z := A *ᵥ y' with hz
  have hzz := hb y' hsum
  have hamgm : 2 * c * (x ⬝ᵥ z) ≤ c ^ 2 * (x ⬝ᵥ x) + z ⬝ᵥ z := by
    have : 0 ≤ ∑ i, (c * x i - z i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    simp only [dotProduct, mul_sum]
    rw [← sub_nonneg]
    calc (0 : ℝ) ≤ ∑ i, (c * x i - z i) ^ 2 := this
      _ = _ := by
        rw [← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
  have hxz : x ⬝ᵥ z ≤ c * (x ⬝ᵥ x + y ⬝ᵥ y) / 2 := by
    have h1 : 2 * c * (x ⬝ᵥ z) ≤ 2 * c * (c * (x ⬝ᵥ x + y ⬝ᵥ y) / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hvar (sq_nonneg c)]
    exact le_of_mul_le_mul_left h1 (by positivity)
  rw [hsplit, dotProduct_add, dotProduct_smul, dotProduct_one, smul_eq_mul]
  have : m * d * ∑ i, x i = d * (∑ i, x i) * (∑ i, y i) / Fintype.card V := by
    rw [hm]; ring
  linarith

end MathlibExt.Combinatorics.SpectralExpander

end
