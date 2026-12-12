/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CrosscapPolygon.CupPairing

/-! # Diagonal, isotropic and representative-level tests for the crosscap pairing -/

open AlgebraicTopology.CrosscapPolygon

noncomputable section

-- The last triangle uses the initial ray of the first pair. The *back* edge is still
-- the last rim loop: the two sides of its pair have the same label and direction.
example : face (g := 3) (n := 1) 1 ((2, true) : Triangle 3) = .ray 0 false ∧
    face (g := 3) (n := 1) 0 ((2, true) : Triangle 3) = .rim 2 := by
  change Edge.ray (finRotate 3 (Fin.last 2)) false = _ ∧ Edge.rim (2 : Fin 3) = _
  rw [finRotate_last]; exact ⟨rfl, rfl⟩

-- In the one-crosscap polygon the square of the generator is nonzero, whereas a sum of
-- two different coordinate generators in genus two is nonzero with zero square.
example : cup 1 (alpha 1 0) (alpha 1 0) ≠ 0 := by
  obtain ⟨h, h'⟩ := cup_basis 1 0 0
  rw [ite_eq_left rfl] at h
  exact fun hz => h' (h.symm.trans hz)

example :
    let u := classOne 2 (normalized 2 (fun _ => 1))
    u ≠ 0 ∧ cup 2 u u = 0 := by
  intro u
  constructor
  · intro h
    have he := congrArg (fun t => firstCoordinate 2 t 0) h
    change firstCoordinate 2 (classOne 2 _) 0 = firstCoordinate 2 0 0 at he
    rw [firstCoordinate_class, map_zero] at he
    exact (by decide : (1 : F) ≠ 0) he
  · apply (orientationCoordinate 2).injective
    rw [map_zero, cup_coordinate]
    simp only [u, firstCoordinate_class, Fin.sum_univ_two]
    decide

private def p : Fin 3 → F := ![1, 1, 0]
private def q : Fin 3 → F := ![0, 1, 1]
private def shift : Bool → F := fun b => if b then 1 else 0

-- Two distinct isotropic classes have nonzero product since their supports meet once.
-- Shifting one representative changes a triangle value but not that product.
example :
    let u := normalized 3 p
    let v := normalized 3 q
    let u' := u + (show Cocycles 3 from (cochains 3).abToCycles shift)
    classOne 3 u' = classOne 3 u ∧ triangleCup 3 u.val v.val (1, false) = 0 ∧
      triangleCup 3 u'.val v.val (1, false) = 1 ∧
      orientationCoordinate 3 (cup 3 (classOne 3 u') (classOne 3 v)) = 1 ∧
      cup 3 (classOne 3 u) (classOne 3 u) = 0 ∧ cup 3 (classOne 3 v) (classOne 3 v) = 0 := by
  intro u v u'
  have he : classOne 3 u' = classOne 3 u := by
    apply (firstCoordinate 3).injective
    rw [firstCoordinate_class, firstCoordinate_class]
    funext j
    change _ + ((1 : F) - 1) = _
    rw [sub_self, add_zero]
  refine ⟨he, by decide, by decide, ?_, ?_⟩
  · rw [he, cup_coordinate, firstCoordinate_class, firstCoordinate_class]
    decide
  · constructor <;> apply (orientationCoordinate 3).injective <;>
      rw [map_zero, cup_coordinate, firstCoordinate_class] <;> decide
