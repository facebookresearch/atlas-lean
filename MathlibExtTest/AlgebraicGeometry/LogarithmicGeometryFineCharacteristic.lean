/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.LogarithmicGeometryFineCharacteristic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Characteristic monoids from fine and fine saturated charts

The quotient in a chart kills precisely the directions sent to units. The
regression uses the quotient of the additive monoid $\mathbb{N}^2$ that kills
its first coordinate, and checks a nontrivial root in its groupification.
-/

namespace MathlibExtTest.AlgebraicGeometry.LogarithmicGeometryFineCharacteristic

open CategoryTheory
open MathlibExt.AlgebraicGeometry.LogStructures
open MathlibExt.AlgebraicGeometry.LogarithmicGeometryFineCharacteristic
open Algebra.GrothendieckAddGroup

universe u v

private abbrev secondCoordinate : AddCon (ℕ × ℕ) := AddCon.ker (AddMonoidHom.snd ℕ ℕ)

-- Killing the first coordinate does not kill a nonzero second coordinate.
example : secondCoordinate.mk' (7, 2) = secondCoordinate.mk' (0, 2) ∧
    secondCoordinate.mk' (7, 2) ≠ 0 := by
  constructor
  · exact secondCoordinate.eq.mpr rfl
  · intro h
    have he : secondCoordinate.mk' (7, 2) = secondCoordinate.mk' (0, 0) := h
    have hn : (2 : ℕ) = 0 := secondCoordinate.eq.mp he
    norm_num at hn

-- The class of (7, 5) minus that of (1, 3) has twice its value represented by (0, 4).
-- The root is represented by (0, 2), not by either numerator or denominator.
example :
    let g := of (secondCoordinate.mk' (7, 5)) - of (secondCoordinate.mk' (1, 3))
    2 • g = of (secondCoordinate.mk' (0, 4)) ∧ g = of (secondCoordinate.mk' (0, 2)) := by
  dsimp only
  have h : of (secondCoordinate.mk' (7, 5)) - of (secondCoordinate.mk' (1, 3)) =
      of (secondCoordinate.mk' (0, 2)) := by
    rw [sub_eq_iff_eq_add, ← map_add, ← map_add]
    exact congrArg (fun q => of q) (secondCoordinate.eq.mpr rfl)
  refine ⟨?_, h⟩
  rw [h, ← map_nsmul, ← map_nsmul]
  rfl

example {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (O : RingSheaf J) (L : LogStructure J O) (fs : HasFineSaturatedCharts J L)
    (p : J.Point.{max u v}) :
    IsFineSaturatedMonoid (characteristicAt J L p) ∧ IsSharpMonoid (characteristicAt J L p) :=
  fs_characteristic J O L fs p

example {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (O : RingSheaf J) (L : LogStructure J O) (fine : HasFineCharts J L)
    (p : J.Point.{max u v}) : IsFineMonoid (characteristicAt J L p) :=
  (WantedExt.AlgebraicGeometry.LogarithmicGeometryWanted.fine_characteristic
    J O L fine p).1

end MathlibExtTest.AlgebraicGeometry.LogarithmicGeometryFineCharacteristic
