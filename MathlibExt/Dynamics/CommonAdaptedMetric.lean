/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.BigOperators.Group.List.Defs

/-!
# A least common adapted metric

A family of maps can meet prescribed Lipschitz bounds in a single dominating metric
precisely when finite compositions satisfy the corresponding product estimates under
a common pointwise cap. The metric is the supremum of normalized pullback distances.
A zero product forces the composition to be constant, so it contributes zero.
-/

public section

namespace MathlibExt.Dynamics

/-- Given a metric `base`, self-maps `T a`, nonnegative rates `r a` and a real cap `B`,
there is a metric with distance at most `B` whose distance is pointwise least among all
real functions `d` dominating the original distance and satisfying
`d (T a x) (T a y) ≤ r a * d x y` for all `a, x, y` if and only if every finite word takes
each pair to points at original distance at most the product of its rates times `B` on that
pair. Words act from left to right, including the empty word. The cap need not itself be a
metric, and the competitors need not be bounded by the cap. -/
theorem exists_least_adapted_metric_iff {X A : Type*} [base : MetricSpace X]
    (T : A → X → X) (r : A → ℝ) (hr : ∀ a, 0 ≤ r a) (B : X → X → ℝ) :
    (∃ m : MetricSpace X, m.dist ≤ B ∧
      IsLeast {d : X → X → ℝ | base.dist ≤ d ∧
        ∀ a x y, d (T a x) (T a y) ≤ r a * d x y} m.dist) ↔
    ∀ (w : List A) (x y : X),
      dist (w.foldl (fun z a => T a z) x) (w.foldl (fun z a => T a z) y) ≤
        (w.map r).prod * B x y := by
  let act (w : List A) (x : X) := w.foldl (fun z a => T a z) x
  let weight (w : List A) := (w.map r).prod
  have cons (a : A) (w : List A) : weight (a :: w) = r a * weight w := rfl
  have nn (w : List A) : 0 ≤ weight w := by
    induction w with
    | nil => exact zero_le_one
    | cons a w ih => exact mul_nonneg (hr a) ih
  have iterate (d : X → X → ℝ) (hdom : base.dist ≤ d)
      (hstep : ∀ a x y, d (T a x) (T a y) ≤ r a * d x y) (w : List A) (x y : X) :
      dist (act w x) (act w y) ≤ weight w * d x y := by
    induction w generalizing x y with
    | nil => simpa [act, weight] using hdom x y
    | cons a w ih =>
      rw [cons, mul_comm (r a), mul_assoc]
      exact (ih (T a x) (T a y)).trans (mul_le_mul_of_nonneg_left (hstep a x y) (nn w))
  constructor
  · rintro ⟨m, hm, ⟨hdom, hstep⟩, _⟩ w x y
    exact (iterate m.dist hdom hstep w x y).trans (mul_le_mul_of_nonneg_left (hm x y) (nn w))
  · intro h
    have cap (w : List A) (x y : X) : dist (act w x) (act w y) ≤ weight w * B x y := h w x y
    let f (x y : X) (w : List A) := dist (act w x) (act w y) / weight w
    let D (x y : X) := ⨆ w, f x y w
    have normalize (x y : X) (w : List A) {b : ℝ} (hb : 0 ≤ b)
        (hw : dist (act w x) (act w y) ≤ weight w * b) : f x y w ≤ b := by
      rcases (nn w).eq_or_lt with hw0 | hp
      · simpa [f, ← hw0] using hb
      exact (div_le_iff₀' hp).mpr hw
    have capped (x y : X) (w : List A) : f x y w ≤ B x y := by
      apply normalize x y w _ (cap w x y)
      have hxy : dist x y ≤ B x y := by simpa [act, weight] using cap [] x y
      exact dist_nonneg.trans hxy
    have lower (x y : X) (w : List A) : f x y w ≤ D x y :=
      le_ciSup (f := f x y) ⟨B x y, by rintro _ ⟨v, rfl⟩; exact capped x y v⟩ w
    have dom (x y : X) : dist x y ≤ D x y := by simpa [f, act, weight] using lower x y []
    have diag (x : X) : D x x = 0 := by simp [D, f]
    have symm (x y : X) : D x y = D y x := by
      unfold D
      exact iSup_congr fun w => by unfold f; rw [dist_comm]
    have tri (x y z : X) : D x z ≤ D x y + D y z := by
      apply ciSup_le
      intro w
      refine le_trans ?_ (add_le_add (lower x y w) (lower y z w))
      unfold f
      rw [← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (nn w)
    have sep (x y : X) (he : D x y = 0) : x = y :=
      dist_eq_zero.mp (le_antisymm ((dom x y).trans_eq he) dist_nonneg)
    have step (a : A) (x y : X) : D (T a x) (T a y) ≤ r a * D x y := by
      apply ciSup_le
      intro w
      apply normalize _ _ _ (mul_nonneg (hr a) (dist_nonneg.trans (dom x y)))
      have bound : dist (act (a :: w) x) (act (a :: w) y) ≤ weight (a :: w) * D x y := by
        rcases (nn (a :: w)).eq_or_lt with hz | hp
        · simpa only [← hz, zero_mul] using cap (a :: w) x y
        exact (div_le_iff₀' hp).mp (lower x y (a :: w))
      rw [cons, mul_comm (r a), mul_assoc] at bound
      exact bound
    refine ⟨{ dist := D, dist_self := diag, dist_comm := symm, dist_triangle := tri,
              eq_of_dist_eq_zero := sep _ _ }, fun x y => ciSup_le (capped x y),
            ⟨dom, step⟩, ?_⟩
    rintro d ⟨hd, hs⟩ x y
    exact ciSup_le fun w => normalize x y w (dist_nonneg.trans (hd x y)) (iterate d hd hs w x y)

end MathlibExt.Dynamics
