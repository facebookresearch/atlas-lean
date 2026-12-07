/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Monoidal.NonsymmetricBraidedWitness
import MathlibExt.CategoryTheory.Tricategory.BraidedDeloop.Basic

/-!
# Braided deloop basic consumer test

Minimal public-API checks for `Tricategory.BraidedDeloop.Basic` at the concrete
`NonsymmetricBraidedWitness` bicharacter category. Pins the hom-bicategory,
`middleFourIso` hom projection onto `tensorμ` with orientation labels `1`/`-1`,
one `braidedComp.mapComp` projection onto `middleFourIso`, the central
nonidentity witness via label `1 ≠ 0`, one `TricategoryStruct.comp'` projection,
and observable noncollapse. Proves no new double-braiding facts and does not
touch `TricategoryData`/cells.

Mathematical source: Cheng–Gurski §2.4 Thm 2.16(1) delooping with tensorator given
by the braiding; Joyal–Street braiding theory. Strategy only; all Lean claims here
are concrete computations.
-/

namespace MathlibExtTest.BraidedDeloopBasicTest

open CategoryTheory MonoidalCategory
open CategoryTheory.NonsymmetricBraidedWitness

section Carrier

-- Hom-bicategory elaborates at the witness.
example (a b : BraidedDeloop Bichar) : Bicategory (a ⟶ b) :=
  inferInstance

end Carrier

section MiddleFour

-- Hom projection is exactly `tensorμ`.
example (X₁ X₂ Y₁ Y₂ : Bichar) :
    (middleFourIso Bichar X₁ X₂ Y₁ Y₂).hom =
      MonoidalCategory.tensorμ X₁ X₂ Y₁ Y₂ :=
  middleFourIso_hom _ _ _ _ _

-- Concrete tensorator label is the nonzero braiding label `1 * 1 = 1`.
example :
    label (middleFourIso Bichar (Bichar.mk 1) (Bichar.mk 1)
      (Bichar.mk 1) (Bichar.mk 1)).hom = 1 := by
  decide

-- Inverse tensorator label exposes the opposite orientation `-1`.
example :
    label (middleFourIso Bichar (Bichar.mk 1) (Bichar.mk 1)
      (Bichar.mk 1) (Bichar.mk 1)).inv = -1 := by
  decide

end MiddleFour

section ExplicitCells

private def a0 : BraidedDeloop Bichar := Unit.unit

private def P0 : (a0 ⟶ a0) × (a0 ⟶ a0) :=
  (MonoidalSingleObj.star Bichar, MonoidalSingleObj.star Bichar)

private def f0 : P0 ⟶ P0 :=
  (Bichar.mk 1, Bichar.mk 1)

private def g0 : P0 ⟶ P0 :=
  (Bichar.mk 1, Bichar.mk 1)

end ExplicitCells

section Tensorator

-- Tensorator at explicit cells is the explicit middle-four iso.
example : ((braidedComp (C := Bichar)).mapComp f0 g0).hom =
    (middleFourIso Bichar (Bichar.mk 1) (Bichar.mk 1)
      (Bichar.mk 1) (Bichar.mk 1)).hom :=
  rfl

-- The concrete tensorator hom is not the identity: labels `1 ≠ 0`.
example :
    ((braidedComp (C := Bichar)).mapComp f0 g0).hom ≠
      𝟙 ((Bichar.mk 1 ⊗ Bichar.mk 1) ⊗ (Bichar.mk 1 ⊗ Bichar.mk 1)) := by
  intro h
  have hcongr := congrArg label h
  have hlab : label (((braidedComp (C := Bichar)).mapComp f0 g0).hom) = 1 := by
    decide
  rw [hlab] at hcongr
  exact (by decide : (1 : ℤ) ≠ 0) hcongr

-- Observable 3-cell carrier is nontrivial (reuses witness non-collapse).
example : Nontrivial (Bichar.mk 1 ⟶ Bichar.mk 1) :=
  hom_nontrivial

end Tensorator

section TricategoryStruct

-- Composition pseudofunctor is exactly `braidedComp`.
example (a b c : BraidedDeloop Bichar) :
    TricategoryStruct.comp' (a := a) (b := b) (c := c) = braidedComp Bichar :=
  rfl

end TricategoryStruct

end MathlibExtTest.BraidedDeloopBasicTest
