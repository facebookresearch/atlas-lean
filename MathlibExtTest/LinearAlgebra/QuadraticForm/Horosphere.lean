/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.QuadraticForm.Horosphere

/-! Tests for the horosphere model on a line and in three-dimensional Euclidean space. -/

open scoped LinearAlgebra.Projectivization OnePoint
open Projectivization ConformalGeometry

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private abbrev W := Line × ℝ × ℝ
private noncomputable abbrev dot (u v : W) := inner ℝ u.1 v.1 - u.2.1 * v.2.2 - u.2.2 * v.2.1

-- The origin and infinity are distinct lines in the actual projective space, not two
-- labels in an abstractly transported topology. A finite point with coordinate 2 has
-- pairing -2 with the origin.
example (x : Line) (hx : ‖x‖ = 2) :
    let Q := {p : ℙ ℝ W | dot p.rep p.rep = 0}
    let o : W := (0, 1, 0)
    let i : W := (0, 0, 1)
    dot o (x, 1, ‖x‖ ^ 2 / 2) = -2 ∧
      ∃ e : OnePoint Line ≃ₜ Q, (e (OnePoint.some 0)).val = mk ℝ o (by simp [o]) ∧
        (e ∞).val = mk ℝ i (by simp [i]) ∧ (e (OnePoint.some 0)).val ≠ (e ∞).val := by
  intro Q o i
  obtain ⟨-, -, -, -, -, -, -, -, -, hdist, ⟨e, hfin, hinf⟩, -⟩ := horosphere_null_cone_embedding 1
  refine ⟨?_, e, ?_, hinf, fun h => OnePoint.coe_ne_infty (0 : Line) (e.injective (Subtype.ext h))⟩
  · calc
      _ = -‖(0 : Line) - x‖ ^ 2 / 2 := by
        simpa only [o, dot, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div] using hdist 0 x
      _ = -2 := by norm_num [hx]
  · simpa [o] using hfin 0

-- The Clifford relation here is the quadratic form of signature (4,1), not the positive
-- product norm on the ambient coordinate space. Both distinct Witt directions are null.
example : ∃ q : QuadraticForm ℝ (EuclideanSpace ℝ (Fin 3) × ℝ × ℝ),
    q (0, 1, 0) = 0 ∧ q (0, 0, 1) = 0 ∧ q (0, 1, 1) = -2 ∧
      Nonempty (CliffordAlgebra q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, q, hq, -, hm⟩ :=
    horosphere_null_cone_embedding 3
  exact ⟨q, by simp [hq], by simp [hq], by norm_num [hq], hm rfl⟩
