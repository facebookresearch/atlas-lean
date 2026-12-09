/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingObjCarrierIso
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Conjugation by two distinct permutation matrices is realized by simultaneous row and
column reindexing. Two orders of composition move different entries to the same output slots. -/

open CategoryTheory

namespace RingObjCarrierCompositionTests

private abbrev A := Matrix (Fin 3) (Fin 3) ℤ

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev R : RingObjCat Type := RingObjCat.mk (A : Type)

private def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private def reindex (e : Equiv.Perm (Fin 3)) : A ≃+* A := Matrix.reindexRingEquiv ℤ e

private def carrierIso (e : Equiv.Perm (Fin 3)) : (A : Type) ≅ (A : Type) where
  hom := ↾fun a ↦ reindex e a
  inv := ↾fun a ↦ (reindex e).symm a
  hom_inv_id := ConcreteCategory.ext_apply (reindex e).symm_apply_apply
  inv_hom_id := ConcreteCategory.ext_apply (reindex e).apply_symm_apply

private local instance (e : Equiv.Perm (Fin 3)) : IsRingHom (carrierIso e).hom where
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ map_zero (reindex e)
  one_hom := ConcreteCategory.ext_apply fun _ ↦ map_one (reindex e)
  add_hom := ConcreteCategory.ext_apply fun p ↦ map_add (reindex e) p.1 p.2
  mul_hom := ConcreteCategory.ext_apply fun p ↦ map_mul (reindex e) p.1 p.2

private def lifted (e : Equiv.Perm (Fin 3)) : R ≅ R := RingObjCat.isoMk (carrierIso e)

private abbrev successive := lifted swap01 ≪≫ lifted swap12
private abbrev direct := lifted (swap01.trans swap12)
private abbrev reversed := lifted swap12 ≪≫ lifted swap01

private def firstInput : A := !![11, 2, 13; 17, 19, 7; 23, 29, 31]
private def secondInput : A := !![0, 5, 0; 0, 0, -4; 9, 0, 0]

private def readEntries (e : R ≅ R) (a : A) : ℤ × ℤ :=
  (e.hom.hom a 2 0, e.hom.hom a 0 1)

example : readEntries successive firstInput = (2, 7) := rfl
example : readEntries direct firstInput = (2, 7) := rfl
example : readEntries reversed firstInput = (7, 23) := rfl

example : readEntries successive secondInput = (5, -4) := rfl
example : readEntries direct secondInput = (5, -4) := rfl
example : readEntries reversed secondInput = (-4, 9) := rfl

end RingObjCarrierCompositionTests
