/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Weighted analytic centers

For an `m × n` real matrix `A`, a vector `b` and nonnegative weights `w`, a weighted analytic
center is an optimal solution of `maximize ∑_{j : w_j > 0} w_j log x_j` subject to `A x = b`,
`x ≥ 0`. With `b = (e, 0)` for the vector `e` of `l` ones, a self-dual weighted analytic center is
a triple `(x, y, s)` with `s_j x_j = y_j` for `j < l`, `s_j x_j = 0` for `j ≥ l`, `s = Aᵀ y`,
`A x = b` and `x, s ≥ 0`: in the source's reading, the Karush–Kuhn–Tucker conditions of the
program whose weights are the multipliers `y_j` of the first `l` constraints. Those conditions are
sufficient: `x` is then a weighted analytic center for these weights.

## Main definitions

* `Domains.Economics.weightedAnalyticCenter`: the weighted analytic centers and the self-dual
  weighted analytic centers.

## Main results

* `Domains.Economics.weightedAnalyticCenter_of_selfDual`: a self-dual weighted analytic center has
  nonnegative multipliers on the first `l` constraints, and is a weighted analytic center for the
  weights given by them.

## Implementation notes

* **The domain of the objective.** In Lean `log 0 = 0`, while the objective is `-∞` at a feasible
  point with `x_j = 0` and `w_j > 0`. A weighted analytic center is required to have `x_j > 0`
  wherever `w_j > 0`, and it is compared with the feasible points that have the same property,
  the domain of the objective. When no feasible point has it, there is no center.
* **Sufficiency.** For `w_j > 0`,
  `w_j (log x'_j - log x_j) ≤ w_j (x'_j / x_j - 1) = s_j (x'_j - x_j)` by `log t ≤ t - 1`; for
  `w_j = 0`, `s_j (x'_j - x_j) = s_j x'_j ≥ 0`; and `∑_j s_j (x'_j - x_j) = yᵀ A (x' - x) = 0`.

## References

* Y. Ye, "A path to the Arrow–Debreu competitive market equilibrium", *Mathematical
  Programming* 111(1–2) (2007), 315–348, doi:10.1007/s10107-006-0065-5 (not read), in the
  numbering of the author's manuscript "February 20, 2004 (revised July 15, 2005)" (the version
  read): Section 2.1 (problem (2) and conditions (3), pp. 4–5) and Section 3.1 (problem (16), the
  definition after Theorem 4 and conditions (17), p. 15, and the conditions for a self-dual
  weighted analytic center before Corollary 3, p. 18).
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped NNReal

namespace Domains.Economics

variable {m n : ℕ}

-- The conditions of a self-dual weighted analytic center imply that `x` is a weighted analytic
-- center for the weights `w_j = y_j` (`j < l`) and `w_j = 0` (`j ≥ l`).
private theorem isWeightedAnalyticCenter_of_selfDual (A : Matrix (Fin m) (Fin n) ℝ) {l : ℕ}
    (hlm : l ≤ m) {b : Fin m → ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ} {s : Fin n → ℝ}
    (h1 : ∀ (j : Fin n) (h : (j : ℕ) < l), s j * x j = y ⟨j, h.trans_le hlm⟩)
    (h2 : ∀ j : Fin n, l ≤ (j : ℕ) → s j * x j = 0) (h3 : s = Aᵀ *ᵥ y) (h4 : A *ᵥ x = b)
    (hx : 0 ≤ x) (hs : 0 ≤ s) (w : Fin n → ℝ≥0)
    (hw1 : ∀ (j : Fin n) (h : (j : ℕ) < l), (w j : ℝ) = y ⟨j, h.trans_le hlm⟩)
    (hw2 : ∀ j : Fin n, l ≤ (j : ℕ) → w j = 0) :
    A *ᵥ x = b ∧ 0 ≤ x ∧ (∀ j, 0 < w j → 0 < x j) ∧
      ∀ x' : Fin n → ℝ, A *ᵥ x' = b → 0 ≤ x' → (∀ j, 0 < w j → 0 < x' j) →
        ∑ j with 0 < w j, (w j : ℝ) * Real.log (x' j) ≤
          ∑ j with 0 < w j, (w j : ℝ) * Real.log (x j) := by
  have hw : ∀ j, (w j : ℝ) = s j * x j := fun j => by
    by_cases hj : (j : ℕ) < l
    · rw [hw1 j hj, h1 j hj]
    · rw [hw2 j (not_lt.1 hj), h2 j (not_lt.1 hj), NNReal.coe_zero]
  have hpos : ∀ j, 0 < w j → 0 < x j := fun j hj => by
    have h : (0 : ℝ) < s j * x j := by rw [← hw j]; exact_mod_cast hj
    have hxj : (0 : ℝ) ≤ x j := hx j
    rcases hxj.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at h
      exact absurd h (lt_irrefl 0)
  refine ⟨h4, hx, hpos, fun x' hx'b hx' hx'w => ?_⟩
  have hdot : ∑ j, s j * (x' j - x j) = 0 := by
    have h : s ⬝ᵥ (x' - x) = 0 := by
      rw [h3, mulVec_transpose, ← dotProduct_mulVec, mulVec_sub, hx'b, h4, sub_self,
        dotProduct_zero]
    simpa [dotProduct] using h
  have hkey : ∀ j ∈ univ.filter (fun j => 0 < w j),
      (w j : ℝ) * Real.log (x' j) - (w j : ℝ) * Real.log (x j) ≤ s j * (x' j - x j) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hxj := hpos j hj.2
    have hx'j := hx'w j hj.2
    have hl := Real.log_le_sub_one_of_pos (div_pos hx'j hxj)
    rw [Real.log_div hx'j.ne' hxj.ne'] at hl
    calc (w j : ℝ) * Real.log (x' j) - (w j : ℝ) * Real.log (x j)
        = (w j : ℝ) * (Real.log (x' j) - Real.log (x j)) := by ring
      _ ≤ (w j : ℝ) * (x' j / x j - 1) := mul_le_mul_of_nonneg_left hl (w j).2
      _ = s j * (x' j - x j) := by
        rw [hw j]
        field_simp
  have hrest : ∀ j ∈ univ.filter (fun j => ¬ 0 < w j), 0 ≤ s j * (x' j - x j) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have h0 : s j * x j = 0 := by
      rw [← hw j]
      exact_mod_cast le_antisymm (not_lt.1 hj.2) (w j).2
    have : s j * (x' j - x j) = s j * x' j := by rw [mul_sub, h0, sub_zero]
    rw [this]
    exact mul_nonneg (hs j) (hx' j)
  have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun j => 0 < w j)
    (fun j => s j * (x' j - x j))
  rw [hdot] at hsplit
  have h1' := Finset.sum_le_sum hkey
  have h2' := Finset.sum_nonneg hrest
  rw [Finset.sum_sub_distrib] at h1'
  linarith

/-- **Weighted analytic center and self-dual weighted analytic center.** Let $A$ be an
$m \times n$ real matrix of full row rank. For $b \in \mathbb{R}^m$ and weights
$w \in \mathbb{R}^n$ with $w \ge 0$, a *weighted analytic center* is an optimal solution of

$$\text{maximize } \sum_{j : w_j > 0} w_j \log x_j \quad\text{subject to}\quad Ax = b, \quad
x \ge 0,$$

that is, a point $x$ with $Ax = b$, $x \ge 0$ and $x_j > 0$ whenever $w_j > 0$, whose objective
value is at least that of every point $x'$ with the same three properties. The other feasible
points, where the objective is $-\infty$, lie outside its domain and are not weighted analytic
centers; when every feasible point has $x_j = 0$ for some $j$ with $w_j > 0$, there is none. Now let
$1 \le l \le m$ and $b = (e, 0)$, with $e \in \mathbb{R}^l$ the vector of ones: $b_i = 1$ for
$i \le l$ and $b_i = 0$ for $i > l$. A *self-dual weighted analytic center* is a point $x$ together
with $y \in \mathbb{R}^m$ and $s \in \mathbb{R}^n$ such that

$$s_j x_j = y_j \ (j \le l), \qquad s_j x_j = 0 \ (j > l), \qquad s = A^{\top} y, \qquad Ax = b,
\qquad x, s \ge 0.$$

Here the value is the pair of the map taking $b$ and $w$ to the set of weighted analytic centers
and of the set of self-dual weighted analytic centers $(x, y, s)$.
The construction uses neither the full row rank of $A$ nor $l \ge 1$, which the statement keeps
from the page.

Source: Y. Ye, "A path to the Arrow–Debreu competitive market equilibrium", *Mathematical
Programming* 111(1–2) (2007), 315–348, doi:10.1007/s10107-006-0065-5 (not read), in the numbering of
the author's manuscript "February 20, 2004 (revised July 15, 2005)" (the version read): Section 2.1
(problem (2), the definition after it and conditions (3), pp. 4–5) and Section 3.1 (problem (16),
the definition after Theorem 4 and conditions (17), p. 15, and the conditions for a self-dual
weighted analytic center, p. 18, which the source notes are homogeneous in $(y, s)$, with the remark
that the normalization $\sum_{j \le l} y_j = 1$ may be added), which are stated there for an
$m \times n$ matrix $A$ of full row rank, $b \in \mathbb{R}^m$ and nonnegative weights (p. 5), and
for $b = (e, 0)$ with $l \le m$ (p. 15). -/
def weightedAnalyticCenter (A : Matrix (Fin m) (Fin n) ℝ) (_hA : A.rank = m) (l : ℕ)
    (_hl : 1 ≤ l) (hlm : l ≤ m) :
    {C : ((Fin m → ℝ) → (Fin n → ℝ≥0) → Set (Fin n → ℝ)) ×
        Set ((Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) //
      (∀ (b : Fin m → ℝ) (w : Fin n → ℝ≥0) (x : Fin n → ℝ), x ∈ C.1 b w ↔
        A *ᵥ x = b ∧ 0 ≤ x ∧ (∀ j, 0 < w j → 0 < x j) ∧
        ∀ x' : Fin n → ℝ, A *ᵥ x' = b → 0 ≤ x' → (∀ j, 0 < w j → 0 < x' j) →
          ∑ j with 0 < w j, (w j : ℝ) * Real.log (x' j) ≤
            ∑ j with 0 < w j, (w j : ℝ) * Real.log (x j)) ∧
      (∀ (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ), (x, y, s) ∈ C.2 ↔
        (∀ (j : Fin n) (h : (j : ℕ) < l), s j * x j = y ⟨j, h.trans_le hlm⟩) ∧
        (∀ j : Fin n, l ≤ (j : ℕ) → s j * x j = 0) ∧ s = Aᵀ *ᵥ y ∧
        A *ᵥ x = (fun i : Fin m => if (i : ℕ) < l then (1 : ℝ) else 0) ∧ 0 ≤ x ∧ 0 ≤ s)} :=
  ⟨(fun b w => {x | A *ᵥ x = b ∧ 0 ≤ x ∧ (∀ j, 0 < w j → 0 < x j) ∧
        ∀ x' : Fin n → ℝ, A *ᵥ x' = b → 0 ≤ x' → (∀ j, 0 < w j → 0 < x' j) →
          ∑ j with 0 < w j, (w j : ℝ) * Real.log (x' j) ≤
            ∑ j with 0 < w j, (w j : ℝ) * Real.log (x j)},
      {p : (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) |
        (∀ (j : Fin n) (h : (j : ℕ) < l), p.2.2 j * p.1 j = p.2.1 ⟨j, h.trans_le hlm⟩) ∧
        (∀ j : Fin n, l ≤ (j : ℕ) → p.2.2 j * p.1 j = 0) ∧ p.2.2 = Aᵀ *ᵥ p.2.1 ∧
        A *ᵥ p.1 = (fun i : Fin m => if (i : ℕ) < l then (1 : ℝ) else 0) ∧ 0 ≤ p.1 ∧
          0 ≤ p.2.2}),
    fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

/-- **Self-dual weighted analytic centers are weighted analytic centers.** Let $A$ be an
$m \times n$ real matrix of full row rank, let $1 \le l \le m$ and $b = (e, 0)$, with
$e \in \mathbb{R}^l$ the vector of ones, and let $x, s \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$
satisfy

$$s_j x_j = y_j \ (j \le l), \qquad s_j x_j = 0 \ (j > l), \qquad s = A^{\top} y, \qquad Ax = b,
\qquad x, s \ge 0.$$

Then $y_1, \dots, y_l \ge 0$, and for the weights $w_j = y_j$ ($j \le l$) and $w_j = 0$ ($j > l$),
$x$ is a weighted analytic center: $x_j > 0$ whenever $w_j > 0$, and
$\sum_{j : w_j > 0} w_j \log x'_j \le \sum_{j : w_j > 0} w_j \log x_j$ for every $x'$ with
$Ax' = b$, $x' \ge 0$ and $x'_j > 0$ whenever $w_j > 0$. The full row rank of $A$ and $l \ge 1$
are not used.

Source: derived here, for the self-dual weighted analytic centers of Y. Ye, "A path to the
Arrow–Debreu competitive market equilibrium", in the numbering of the author's manuscript of
July 15, 2005, Section 3.1, p. 18, where Corollary 3 states these conditions, without the second
one, as necessary and sufficient when the feasible set is bounded and has a nonempty interior and
$A^{\top} y \ge 0$ implies $y_1, \dots, y_l \ge 0$; the sufficiency is derived here without these
assumptions. -/
theorem weightedAnalyticCenter_of_selfDual (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m)
    (l : ℕ) (hl : 1 ≤ l) (hlm : l ≤ m) (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ)
    (h : (x, y, s) ∈ (weightedAnalyticCenter A hA l hl hlm).1.2) :
    (∀ (j : Fin n) (h : (j : ℕ) < l), 0 ≤ y ⟨j, h.trans_le hlm⟩) ∧
      ∀ w : Fin n → ℝ≥0, (∀ (j : Fin n) (h : (j : ℕ) < l), (w j : ℝ) = y ⟨j, h.trans_le hlm⟩) →
        (∀ j : Fin n, l ≤ (j : ℕ) → w j = 0) →
        x ∈ (weightedAnalyticCenter A hA l hl hlm).1.1
          (fun i : Fin m => if (i : ℕ) < l then (1 : ℝ) else 0) w := by
  obtain ⟨h1, h2, h3, h4, hx, hs⟩ := ((weightedAnalyticCenter A hA l hl hlm).2.2 x y s).1 h
  refine ⟨fun j hj => ?_, fun w hw1 hw2 => ((weightedAnalyticCenter A hA l hl hlm).2.1 _ w x).2
    (isWeightedAnalyticCenter_of_selfDual A hlm h1 h2 h3 h4 hx hs w hw1 hw2)⟩
  rw [← h1 j hj]
  exact mul_nonneg (hs j) (hx j)

end Domains.Economics
