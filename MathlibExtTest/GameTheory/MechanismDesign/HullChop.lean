/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.HullChop
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for raising, flattening and chopping a Lemma 2 curve

`r = min (2q) (min (1/4 + q) (1 - q))`: Lemma 2 shape with `a = 3/8`, `r(0) = 0`, `r(a) = 5/8`.
* `c = 1/8`, `d = 1/16`: `hullChop` keeps the shape, with value `1/16` at `0`.
* `c = r(0) = 0`, `d = 0`: `hullChop` is `r` on `[0, 1]`.
* The full chop `d = c = 1/8`: value `0` at `0`.
* `r ≤ hullChop r a c d + d`, and the family member with raised intercept `3/16` lies below the
  raise of the family member with `c = 1/8`.
* Control for `d ≤ c`: at `d = 3/16 > c = 1/8` the value at `0` is negative.
-/

open Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExtTest.GameTheory.MechanismDesign.HullChop
private lemma concave_affine (s u : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => s + u * q) :=
  ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq (by
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring)⟩

/-- The curve `min (2q) (min (1/4 + q) (1 - q))`: slope `2` on `[0, 1/4]`, slope `1` on
`[1/4, 3/8]`, then linear to `(1, 0)`; peak `5/8` at `a = 3/8`. -/
private noncomputable def r (q : ℝ) : ℝ := min (2 * q) (min (1 / 4 + q) (1 - q))

private lemma r_concave : ConcaveOn ℝ (Icc 0 1) r := by
  refine ((concave_affine 0 2).inf ((concave_affine (1 / 4) 1).inf
    (concave_affine 1 (-1)))).congr fun q _ => ?_
  change min (0 + 2 * q) (min (1 / 4 + 1 * q) (1 + -1 * q)) =
    min (2 * q) (min (1 / 4 + q) (1 - q))
  congr 1
  · ring
  · congr 1 <;> ring

private lemma r_cont : ContinuousOn r (Icc 0 1) := by unfold r; fun_prop
private lemma r0 : r 0 = 0 := by norm_num [r]
private lemma r_mid {q : ℝ} (h1 : 1 / 4 ≤ q) (h2 : q ≤ 3 / 8) : r q = 1 / 4 + q := by
  simp only [r]
  rw [min_eq_left (show 1 / 4 + q ≤ 1 - q by linarith),
    min_eq_right (show 1 / 4 + q ≤ 2 * q by linarith)]
private lemma r_tail {q : ℝ} (h1 : 3 / 8 ≤ q) : r q = 1 - q := by
  simp only [r]
  rw [min_eq_right (show 1 - q ≤ 1 / 4 + q by linarith),
    min_eq_right (show 1 - q ≤ 2 * q by linarith)]
private lemma r_a : r (3 / 8) = 5 / 8 := by rw [r_tail le_rfl]; norm_num
private lemma r_mono : MonotoneOn r (Icc 0 (3 / 8)) := by
  intro x hx y hy hxy
  simp only [r]
  rw [min_eq_left (by linarith [hx.2] : 1 / 4 + x ≤ 1 - x),
    min_eq_left (by linarith [hy.2] : 1 / 4 + y ≤ 1 - y)]
  exact min_le_min (by linarith) (by linarith)
private lemma r_lin : ∀ q ∈ Icc (3 / 8 : ℝ) 1, r q = r (3 / 8) * (1 - q) / (1 - 3 / 8) := by
  intro q hq; rw [r_tail hq.1, r_a]; ring
private lemma r_le (q : ℝ) : r q ≤ 5 / 8 := by
  simp only [r]
  rcases le_total q (3 / 8) with h | h
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))


/-- `c = 1/8`, `d = 1/16`: the shape of Lemma 2, and the value `1/16` at `0`. -/
example : MonotoneOn (hullChop r (3 / 8) (1 / 8) (1 / 16)) (Icc 0 (3 / 8)) ∧
    hullChop r (3 / 8) (1 / 8) (1 / 16) 0 = 1 / 16 := by
  obtain ⟨-, -, h0, -, hm, -⟩ := hullChop_shape r_concave r_cont (by rw [r0])
    (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num)
    r_mono r_lin (c := 1 / 8) (d := 1 / 16)
    (by rw [r0]; norm_num) (by rw [r_a]; norm_num) (by norm_num)
  exact ⟨hm, by rw [h0]; norm_num⟩

/-- The full chop `d = c = 1/8` has value `0` at `0`. -/
example : hullChop r (3 / 8) (1 / 8) (1 / 8) 0 = 0 := by
  obtain ⟨-, -, h0, -⟩ := hullChop_shape r_concave r_cont (by rw [r0])
    (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num)
    r_mono r_lin (c := 1 / 8) (d := 1 / 8)
    (by rw [r0]; norm_num) (by rw [r_a]; norm_num) le_rfl
  rw [h0]; norm_num

/-- At `c = r(0)`, `d = 0` the family member is `r`. -/
example {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : hullChop r (3 / 8) (r 0) 0 q = r q :=
  hullChop_eqOn_self r_concave r_cont (by rw [r0]) (by norm_num) (by norm_num) r_mono r_lin hq

/-- Control for `d ≤ c`: at `d = 3/16 > c = 1/8` the value at `0` is negative. -/
example : hullChop r (3 / 8) (1 / 8) (3 / 16) 0 < 0 := by
  have hz : interceptHull r (1 / 8) 0 = 1 / 8 := interceptHull_zero r_cont (by rw [r0]; norm_num)
  have : hullChop r (3 / 8) (1 / 8) (3 / 16) 0 ≤
      interceptHull r (1 / 8) (min 0 (3 / 8)) - 3 / 16 :=
    min_le_left _ _
  rw [min_eq_left (by norm_num), hz] at this
  linarith

private lemma hd : (1 / 16 : ℝ) ≤ interceptHull r (1 / 8) (3 / 8) := by
  have := le_interceptHull (c := 1 / 8) r_cont (⟨by norm_num, by norm_num⟩ : (3 / 8 : ℝ) ∈ Icc 0 1)
  rw [r_a] at this; linarith

/-- `r ≤ hullChop r a c d + d`, at `c = 1/8`, `d = 1/16`. -/
example {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : r x ≤ hullChop r (3 / 8) (1 / 8) (1 / 16) x + 1 / 16 :=
  le_hullChop_add r_cont (by rw [r0]) (by norm_num) (by norm_num) r_mono r_lin (by norm_num) hd hx

/-- Raising the intercept of the family member `hullChop r a (1/8) (1/16)` to `e = 1/8` dominates
the family member with `c' = 3/16`. -/
example {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    hullChop r (3 / 8) (3 / 16) (1 / 16) q ≤
      interceptHull (hullChop r (3 / 8) (1 / 8) (1 / 16)) (1 / 8) q := by
  obtain ⟨-, hcont, -⟩ := hullChop_shape r_concave r_cont (by rw [r0])
    (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num) r_mono r_lin (c := 1 / 8) (d := 1 / 16)
    (by rw [r0]; norm_num) (by rw [r_a]; norm_num) (by norm_num)
  exact hullChop_le_interceptHull r_cont (by rw [r0]) (by norm_num) (by norm_num) r_mono r_lin
    (by norm_num) hd hcont (by norm_num) hq

#print axioms hullChop_shape
#print axioms hullChop_eqOn_self
#print axioms hullChop_le_interceptHull
#print axioms interceptHull_shape_of_le

end MathlibExtTest.GameTheory.MechanismDesign.HullChop
