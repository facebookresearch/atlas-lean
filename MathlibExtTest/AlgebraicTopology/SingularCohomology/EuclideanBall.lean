/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.EuclideanBall
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.Grp.Zero

/-! # Detecting support, the top degree and coefficient orders -/

noncomputable section

open CategoryTheory Limits ZeroObject Opposite AlgebraicTopology EuclideanBallCohomology

namespace EuclideanBallTest

private abbrev G := AddCommGrpCat.of (ZMod 4)
private def D := stages G 2 2
private def first : D.obj 0 ≅ G := stageIso G 2 2 (r := (0 : ℕ) + 1) (by norm_num) ≪≫
  eqToIso (ite_eq_left rfl)
private def readLimit : colimit D ≅ G := colimitIso G 2 2 ≪≫ eqToIso (ite_eq_left rfl)

-- Start with 2 mod 4 on the closed unit disk. Enlarge the support to radius 6 and then
-- pass to the limit; its value in the original normalization is still 2, not 0.
example : ∃ c : D.obj 5, c ≠ 0 ∧ c + c = 0 ∧ readLimit.hom (colimit.ι D 5 c) = (2 : ZMod 4) := by
  let a := first.inv (2 : ZMod 4)
  let m : D.obj 0 ⟶ D.obj 5 := D.map (homOfLE (by decide : 0 ≤ 5))
  have he : m ≫ colimit.ι D 5 ≫ readLimit.hom = first.hom := by
    let t : (if 2 = 2 then G else 0) ≅ G := eqToIso (ite_eq_left rfl)
    exact from_first_assoc G 2 2 5 t.hom
  have hval : readLimit.hom (colimit.ι D 5 (m a)) = 2 :=
    (ConcreteCategory.congr_hom he a).trans (ConcreteCategory.congr_hom first.inv_hom_id 2)
  refine ⟨m a, fun hz => ?_, ?_, hval⟩
  · rw [hz, map_zero, map_zero] at hval; exact (by decide : (0 : ZMod 4) ≠ 2) hval
  · change m (first.inv 2) + m (first.inv 2) = 0
    rw [← map_add]
    rw [← map_add, show (2 : ZMod 4) + 2 = 0 by decide, map_zero, map_zero]

-- The line and a point are both contractible. Their compactly supported groups in degree
-- one cannot be isomorphic, although the ordinary homotopy type agrees.
example : ¬Nonempty (colimit (stages G 1 1) ≅ colimit (stages G 0 1)) := by
  rintro ⟨e⟩
  let a : colimit (stages G 1 1) ≅ G := colimitIso G 1 1 ≪≫ eqToIso (ite_eq_left rfl)
  let b : colimit (stages G 0 1) ≅ 0 := colimitIso G 0 1 ≪≫ eqToIso (ite_eq_right (by decide))
  have z := (Iso.isZero_iff (a.symm ≪≫ e ≪≫ b)).mpr (isZero_zero _)
  have := AddCommGrpCat.subsingleton_of_isZero z
  exact (by decide : (0 : ZMod 4) ≠ 1) (Subsingleton.elim (0 : G) 1)

-- The group for radius zero in positive dimension has not been silently discarded.
example : IsIso ((relativeSingularCohomologyFunctor G 1).map
    (restriction (by norm_num : (0 : ℝ) ≤ 7) 1).op) ∧
    Nonempty ((relativeSingularCohomologyFunctor G 1).obj (op (ballPair 1 0)) ≅ G) := by
  exact ⟨isIso_transition G 1 1 (r := 0) (s := 7) le_rfl (by norm_num),
    ⟨stageIso G 1 1 le_rfl ≪≫ eqToIso (ite_eq_left rfl)⟩⟩

end EuclideanBallTest
