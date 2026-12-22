/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CellularCohomology.MooreCup.Spaces
import MathlibExt.AlgebraicTopology.CellularCohomology.MooreCup.Grading
import MathlibExt.AlgebraicTopology.CellularCohomology.MooreCup.Bockstein

open MooreCup MooreCup.Attachment CategoryTheory Limits SimplexCategory Opposite
open scoped Simplicial BigOperators

-- Signs are integral: before passing to parity the two odd basis elements anticommute.
example : (elementary (1 : ℤ) .v .pt * elementary (1 : ℤ) .pt .u : Co (1 : ℤ)) .v .u = -1 ∧
    (elementary (1 : ℤ) .pt .u * elementary (1 : ℤ) .v .pt : Co (1 : ℤ)) .v .u = 1 := by
  constructor <;> decide +kernel

-- Halving before reduction links two cells; trying to use only one summand fails.
example : half (elementary (0 : ℤ) .c .b) = elementary 0 .c .u + elementary 0 .v .b := by
  funext j i; cases j <;> cases i <;> decide +kernel

example : d (elementary (1 : ℤ) .c .u) ≠ 0 := (mixed_summands_not_closed 1).2

-- Different integral lifts have the same connecting class.
example (x y : Co (1 : ℤ)) (e : red 1 x = red 1 y) :
    classOf 1 ⟨half x,half_closed x⟩ = classOf 1 ⟨half y,half_closed y⟩ := by
  rw [← connecting_lift, ← connecting_lift, e]

example : genF 1 .a * connecting 1 (red 1 (elementary 1 .c .b)) ≠ 0 := by
  rw [connecting_mixed, cup_mixed, ite_eq_right (by decide)]; exact (torsion_order ..).1

example : genF (-3) .a * genT (-3) .mix = genT (-3) .topv := by
  rw [cup_mixed, ite_eq_right (by decide)]

example : genF 2 .a * genT 2 .mix = 0 := by rw [cup_mixed, ite_eq_left (by decide)]

-- There is no forgotten third degree-five class in the wedge product pairing.
example (x y : H 0) (hx : Pure 0 2 x) (hy : Pure 0 5 y) : x*y = 0 :=
  wedge_pairing_zero x y hx hy

-- An arbitrary additive class moves to the other model with its precise degree intact.
example (x : H 1) : Pure 0 6 (additiveIso 1 0 x) ↔ Pure 1 6 x := additiveIso_degree ..

example (x y : axisH 1 .first) (hx : axisPure 1 .first 2 x) (hy : axisPure 1 .first 4 y) :
    x*y = 0 := factor_positive _ _ (by decide) (by decide) hx hy

-- Native homology classes in degrees two and five with genuinely nonzero integral product.
example : ∃ x : (complex 1).homology (2 : ℤ), ∃ y : (complex 1).homology (5 : ℤ),
    (native 1 2 x).val * (native 1 5 y).val ≠ 0 := by
  refine ⟨(native 1 2).symm ⟨genF 1 .a, (mem_classes ..).mpr (genF_pure 1 .a)⟩,
    (native 1 5).symm ⟨genT 1 .mix, (mem_classes ..).mpr (genT_pure 1 .mix)⟩,?_⟩
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  change genF 1 .a * genT 1 .mix ≠ 0
  rw [cup_mixed, ite_eq_right (by decide)]; exact (torsion_order ..).1

-- The fold is positive two on the normalized sphere generator, not twice the constant cochain.
example : (∑ i : Fin 4, (-1 : ℤ)^i.val * area (SSet.yonedaEquiv (SSet.boundary.ι i ≫ fold))) = 2 :=
  incidence_counterexample.1

example : area (triangle (𝟙 ⦋2⦌)) ≠ area (vertex ⦋2⦌) := by rw [area_triangle, area_base]; decide

example : pushout.inr (fold ≫ secondSphere) (SSet.boundary 3).ι ≫ collapseFour =
    pushout.inr _ _ := collapseFour_tetrahedron

example : ¬∃ e : H 1 ≃+* H 0, ∀ n x, Pure 1 n x → Pure 0 n (e x) := counterexample.2.2
