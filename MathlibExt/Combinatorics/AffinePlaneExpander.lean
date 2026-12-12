/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.RotationMapExpansion
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# The affine-plane expander

In two steps, the second edge label fixes the final row. For any row other than the starting
row, varying the first label hits every point of that row exactly once. For the starting row,
every first label brings the walk back to its starting point. The resulting two-step operator
is an average plus a multiple of the projection that removes row means.
-/

namespace MathlibExt.Combinatorics.RotationMap

open Finset
open scoped BigOperators

/-- **Affine-plane rotation map.** Over a field $K$, the vertices are the pairs $(a,b)$ and the
labels are elements of $K$. Label $c$ leads from $(a,b)$ to $(c,ac-b)$, with return label $a$.

Source: O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and
new constant-degree expanders*, [§5.1, pp. 177–178](https://arxiv.org/pdf/math/0406038#page=21).
Their graph is over a finite field and uses a different labelling of the same neighbours. -/
@[expose] public def affinePlane (K : Type*) [Field K] : RotationMap (K × K) K where
  rot p := ((p.2, p.1.1 * p.2 - p.1.2), p.1.1)
  rot_rot := by rintro ⟨⟨a, b⟩, c⟩; simp [mul_comm c a]

variable {K : Type*} [Field K] [Fintype K]

private lemma walk_row (f : K × K → ℝ) (a b : K) :
    (affinePlane K).normalizedWalk f (a, b) = 𝔼 c : K, f (c, a * c - b) := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]; rfl

private lemma two_steps (f : K × K → ℝ) (a b : K) :
    (affinePlane K).normalizedWalk ((affinePlane K).normalizedWalk f) (a, b) =
      (𝔼 p, f p) + 1 / (Fintype.card K : ℝ) * (f (a, b) - 𝔼 y, f (a, y)) := by
  classical
  let row (u : K) := 𝔼 y : K, f (u, y)
  have line (u : K) : (𝔼 c : K, f (u, c * u - (a * c - b))) =
      row u + if u = a then f (a, b) - row a else 0 := by
    by_cases h : u = a
    · subst u
      simp [mul_comm a]
    · rw [ite_eq_right h, add_zero]
      let e := (Equiv.mulLeft₀ (u - a) (sub_ne_zero.mpr h)).trans (Equiv.addRight b)
      refine Fintype.expect_equiv e _ _ (fun c => ?_)
      change f (u, c * u - (a * c - b)) = f (u, (u - a) * c + b)
      ring_nf
  simp_rw [walk_row]
  rw [expect_comm]; simp_rw [line]
  rw [expect_add_distrib]
  have hrow : (𝔼 u, row u) = 𝔼 p, f p := (expect_product univ univ f).symm
  rw [hrow, Fintype.expect_eq_sum_div_card (fun u => if u = a then _ else _)]
  simp [row, div_eq_inv_mul]

-- Row averaging is an orthogonal projection: the product with the row mean averages to a square.
omit [Field K] in
private lemma row_correction_nonneg (f : K × K → ℝ) :
    0 ≤ 𝔼 p : K × K, f p * (𝔼 y, f (p.1, y)) := by
  change 0 ≤ 𝔼 p ∈ (univ : Finset K) ×ˢ univ, f p * (𝔼 y, f (p.1, y))
  rw [expect_product]
  simp_rw [← expect_mul]
  exact expect_nonneg fun _ _ => mul_self_nonneg _

private lemma energy (f : K × K → ℝ) (hf : (𝔼 p, f p) = 0) :
    (𝔼 p, ((affinePlane K).normalizedWalk f p) ^ 2) = (1 / (Fintype.card K : ℝ)) *
      ((𝔼 p, f p ^ 2) - 𝔼 p, f p * (𝔼 y, f (p.1, y))) := by
  let G := affinePlane K
  calc
    _ = 𝔼 p : K × K, f p * G.normalizedWalk (G.normalizedWalk f) p := by
      simpa only [sq] using G.normalizedWalk_selfAdjoint f (G.normalizedWalk f)
    _ = 𝔼 p : K × K, (1 / (Fintype.card K : ℝ)) * (f p ^ 2 - f p * (𝔼 y, f (p.1, y))) := by
      refine expect_congr rfl (fun ⟨a, b⟩ _ => ?_)
      rw [show G.normalizedWalk (G.normalizedWalk f) (a, b) = _ from two_steps f a b, hf]
      dsimp only [Prod.fst]; ring
    _ = _ := by rw [← mul_expect, expect_sub_distrib]

private lemma spectral_bound :
    (affinePlane K).walkLambda ≤ Real.sqrt (1 / (Fintype.card K : ℝ)) := by
  have hq : 0 ≤ 1 / (Fintype.card K : ℝ) := by positivity
  refine (affinePlane K).walkLambda_le_of_bound ⟨Real.sqrt_nonneg _, fun f hf => ?_⟩
  rw [Real.sq_sqrt hq, energy f hf]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (row_correction_nonneg f)) hq

/-- **Two-step walk and spectral expansion of the affine-plane graph.** Let $K$ be a finite
field of order $q$. For every real function on $K^2$, its two-step walk average at $(a,b)$ is
the uniform mean of the function plus $1/q$ times the difference between its value at $(a,b)$
and its mean on row $a$. The absolute spectral expansion is at most $\sqrt{1/q}$.

Source: O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and
new constant-degree expanders*, [§5.1, Lemma 5.1 and its proof, p. 178](https://arxiv.org/pdf/math/0406038#page=22).
The two-step formula expresses their squared walk matrix on functions. -/
public theorem affinePlane_two_steps_and_expansion (K : Type*) [Field K] [Fintype K] :
    (∀ (f : K × K → ℝ) (a b : K),
      (affinePlane K).normalizedWalk ((affinePlane K).normalizedWalk f) (a, b) =
        (𝔼 p, f p) + 1 / (Fintype.card K : ℝ) * (f (a, b) - 𝔼 y, f (a, y))) ∧
      (affinePlane K).walkLambda ≤ Real.sqrt (1 / (Fintype.card K : ℝ)) :=
  ⟨two_steps, spectral_bound⟩

/-- **Exact spectral expansion of the affine-plane graph.** Over a finite field of order $q$,
the absolute spectral expansion of the affine-plane graph is $1/\sqrt{q}$.

Source: O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and
new constant-degree expanders*, [§5.1, proof of Lemma 5.1, p. 178](https://arxiv.org/pdf/math/0406038#page=22). -/
public theorem affinePlane_walkLambda_eq (K : Type*) [Field K] [Fintype K] :
    (affinePlane K).walkLambda = Real.sqrt (1 / (Fintype.card K : ℝ)) := by
  classical
  refine spectral_bound.antisymm ?_
  -- Opposite columns have opposite values and cancel on every row.
  let f (p : K × K) : ℝ := (if p.2 = 0 then 1 else 0) - (if p.2 = 1 then 1 else 0)
  have hrow (x : K) : (𝔼 y, f (x, y)) = 0 := by
    simp [f, Fintype.expect_eq_sum_div_card, sum_sub_distrib]
  have hf : (𝔼 p, f p) = 0 := by
    change (𝔼 p ∈ (univ : Finset K) ×ˢ univ, f p) = 0
    rw [expect_product]; simp_rw [hrow]; simp
  have hp : 0 < 𝔼 p, f p ^ 2 := expect_pos' (fun _ _ => sq_nonneg _)
    ⟨(0, 0), mem_univ _, by simp [f]⟩
  obtain ⟨hpos, hbound⟩ := (affinePlane K).walkLambda_isLeast.1
  have h := hbound f hf
  rw [energy f hf] at h
  simp_rw [hrow] at h
  simp only [mul_zero, expect_const_zero, sub_zero] at h
  exact Real.sqrt_le_iff.mpr ⟨hpos, le_of_mul_le_mul_right h hp⟩

end MathlibExt.Combinatorics.RotationMap
