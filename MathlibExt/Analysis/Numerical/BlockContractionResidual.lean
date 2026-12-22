/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Residual bounds for a contracting iterate

When a map is Lipschitz but need not contract in one step, a contracting iterate can
still give an error certificate from a single application of the original map.
-/

public section

open Function
open scoped BigOperators NNReal

namespace MathlibExt.Analysis.Numerical

variable {α : Type*} {f : α → α} {L q : ℝ≥0}

/-- For an `L`-Lipschitz map, the displacement after `n` applications is bounded by
the initial one-step displacement times the sum of the first `n` powers of `L`. -/
theorem dist_iterate_le_sum_mul_residual [PseudoMetricSpace α]
    (hf : LipschitzWith L f) (x : α) (n : ℕ) :
    dist ((f^[n]) x) x ≤ (∑ k ∈ Finset.range n, (L : ℝ) ^ k) * dist (f x) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Finset.sum_range_succ, add_mul]
    have h := (hf.iterate n).dist_le_mul (f x) x
    rw [NNReal.coe_pow] at h
    calc
      _ ≤ dist ((f^[n]) (f x)) ((f^[n]) x) + dist ((f^[n]) x) x :=
        dist_triangle _ _ _
      _ ≤ (L : ℝ) ^ n * dist (f x) x +
          (∑ k ∈ Finset.range n, (L : ℝ) ^ k) * dist (f x) x := add_le_add h ih
      _ = _ := add_comm _ _

/-- Let `p` be a fixed point of an `L`-Lipschitz map `f`. If its `m`th iterate is
`q`-Lipschitz with `q < 1`, then the distance from `x` to `p` is bounded by the
one-step residual at `x`, amplified by the first `m` powers of `L` and divided by
`1 - q`. The one-step constant `L` need not be less than one. -/
theorem dist_fixed_le_of_contracting_iterate [MetricSpace α]
    (hf : LipschitzWith L f) {m : ℕ} (hq : ContractingWith q (f^[m]))
    {p : α} (hp : IsFixedPt f p) (x : α) :
    dist x p ≤ ((∑ k ∈ Finset.range m, (L : ℝ) ^ k) * dist (f x) x) / (1 - q) := by
  calc
    dist x p ≤ dist x ((f^[m]) x) / (1 - q) :=
      hq.dist_le_of_fixedPoint x (Function.IsFixedPt.iterate hp m)
    _ ≤ _ := (div_le_div_iff_of_pos_right hq.one_sub_K_pos).2 <| by
      rw [dist_comm x ((f^[m]) x)]
      exact dist_iterate_le_sum_mul_residual hf x m

end MathlibExt.Analysis.Numerical
