/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.TreeMetric
import Mathlib.Tactic.Linarith

/-! # Distance from a point to a marked position on a tree segment -/

@[expose] public section

namespace MathlibExt.Biology.Phylogenetics.Buneman

/-- Let `d` be a symmetric real dissimilarity satisfying the four-point condition, with
`d Y Y = 0`. The endpoints `U,V` have distance `r-l`; the distances of `Y` to them are `k-l`
and `r-k`, so `Y` is at coordinate `k` on their segment. If `X` has endpoint distances
`h+(t-l)` and `h+(r-t)`, then its distance to `Y` is `h+|t-k|`. On a tree, `t` is the coordinate
of the foot of `X`, and `h` is the length from `X` to its foot. The conclusion needs neither
strictly positive lengths nor a choice of root.

Sources: derived here from the four-point condition of P. Buneman, “A note on the metric
properties of trees”, Journal of Combinatorial Theory B 17 (1974), 48–50. -/
theorem FourPointCondition.dist_eq_height_add_abs_sub {I : Type*} {d : I → I → ℝ}
    (hd : FourPointCondition d) (hs : ∀ i j, d i j = d j i) {U V Y X : I}
    (hY : d Y Y = 0) {l r k t h : ℝ} (hUV : d U V = r - l)
    (hUY : d U Y = k - l) (hVY : d V Y = r - k)
    (hUX : d U X = h + (t - l)) (hVX : d V X = h + (r - t)) :
    d Y X = h + |t - k| := by
  have hu := hd U X Y Y
  have hv := hd V X Y Y
  simp only [hY, add_zero, max_self, hs X Y, hUY, hUX] at hu
  simp only [hY, add_zero, max_self, hs X Y, hVY, hVX] at hv
  have hq := hd Y X U V
  rw [hUV, hs Y U, hs X V, hs Y V, hs X U, hUY, hVX, hVY, hUX] at hq
  rcases le_total k t with ht | ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    rw [max_eq_right (by linarith only [ht])] at hq
    linarith only [hu, hq]
  · rw [abs_of_nonpos (sub_nonpos.mpr ht)]
    rw [max_eq_left (by linarith only [ht])] at hq
    linarith only [hv, hq]

end MathlibExt.Biology.Phylogenetics.Buneman
