/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingFunctorCoherence
import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingPointwise
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic

/-! The two transports of a unital product projection retain its diagonal section and its
nonzero kernel. Distinct matrix entries label the selected stage and factor. -/

noncomputable section

open CategoryTheory Functor

namespace RingTransportSplitProjectionTest

private abbrev K := Discrete (Fin 4)
private abbrev J := Discrete (Fin 3)
private abbrev I := Discrete Bool

private def first : J ⥤ K := Discrete.functor fun j ↦ Discrete.mk j.succ
private def second : I ⥤ J := Discrete.functor fun i ↦ Discrete.mk (if i then 2 else 0)
private abbrev F : (K ⥤ Type) ⥤ (J ⥤ Type) := (whiskeringLeft J K (Type)).obj first
private abbrev G : (J ⥤ Type) ⥤ (I ⥤ Type) := (whiskeringLeft I J (Type)).obj second

private abbrev Mat (j : Fin 4) := Matrix (Fin 2) (Fin 2) (ZMod (j.val + 5))
private abbrev Pair (j : Fin 4) := Mat j × Mat j

private abbrev bundle (A : Fin 4 → Type) [∀ j, Ring (A j)] : RingObjCat (K ⥤ Type) :=
  RingObjCat.ofFunctor (Discrete.functor fun j ↦ RingCat.of (A j))

private def bundleMap {A B : Fin 4 → Type} [∀ j, Ring (A j)] [∀ j, Ring (B j)]
    (m : ∀ j, A j →+* B j) : bundle A ⟶ bundle B where
  hom := {
    app j := TypeCat.ofHom (m j.as)
    naturality i j f := by
      obtain rfl : i = j := IsDiscrete.eq_of_hom f
      obtain rfl : f = 𝟙 i := Subsingleton.elim _ _
      simp }
  isRingHom := by
    let _ : RingObj (bundle A).X := (bundle A).ringObj
    let _ : RingObj (bundle B).X := (bundle B).ringObj
    exact { zero_hom := by ext j x; exact (m j.as).map_zero
            add_hom := by ext j x; exact (m j.as).map_add x.1 x.2
            one_hom := by ext j x; exact (m j.as).map_one
            mul_hom := by ext j x; exact (m j.as).map_mul x.1 x.2 }

private def project : bundle Pair ⟶ bundle Mat := bundleMap fun j ↦ RingHom.fst (Mat j) (Mat j)
private def sectionArrow : bundle Mat ⟶ bundle Pair :=
  bundleMap fun j ↦ (RingHom.id (Mat j)).prod (RingHom.id (Mat j))

private abbrev direct := (F ⋙ G).mapRingObj
private abbrev successive := F.mapRingObj ⋙ G.mapRingObj
private abbrev compare := mapRingObjCompIso F G

private abbrev forwardDirect {P Q : RingObjCat (K ⥤ Type)} (f : P ⟶ Q) :=
  direct.map f ≫ compare.hom.app Q
private abbrev forwardSuccessive {P Q : RingObjCat (K ⥤ Type)} (f : P ⟶ Q) :=
  compare.hom.app P ≫ successive.map f
private abbrev inverseSuccessive {P Q : RingObjCat (K ⥤ Type)} (f : P ⟶ Q) :=
  successive.map f ≫ compare.inv.app Q
private abbrev inverseDirect {P Q : RingObjCat (K ⥤ Type)} (f : P ⟶ Q) :=
  compare.inv.app P ≫ direct.map f

private abbrev lo : I := Discrete.mk false
private abbrev hi : I := Discrete.mk true
private abbrev stage (i : I) := (first.obj (second.obj i)).as

private def projectInput (i : I) : Pair (stage i) :=
  (Matrix.single 0 1 7, Matrix.single 1 0 5)
private def inverseInput (i : I) : Pair (stage i) :=
  (Matrix.single 1 0 11, Matrix.single 0 1 3)
private def sectionInput (i : I) : Mat (stage i) := Matrix.single 1 0 9
private def inverseSectionInput (i : I) : Mat (stage i) := Matrix.single 0 1 13

private def entries {j : Fin 4} (x : Mat j) : ZMod (j.val + 5) × ZMod (j.val + 5) :=
  (x 0 1, x 1 0)

-- The independently chosen factor on the right must not contribute to the projection.
example :
    entries ((forwardDirect project).hom.app lo (projectInput lo)) = (1, 0) ∧
    entries ((forwardDirect project).hom.app hi (projectInput hi)) = (7, 0) ∧
    entries ((forwardSuccessive project).hom.app lo (projectInput lo)) = (1, 0) ∧
    entries ((forwardSuccessive project).hom.app hi (projectInput hi)) = (7, 0) := by
  decide

example :
    entries ((inverseSuccessive project).hom.app lo (inverseInput lo)) = (0, 5) ∧
    entries ((inverseSuccessive project).hom.app hi (inverseInput hi)) = (0, 3) ∧
    entries ((inverseDirect project).hom.app lo (inverseInput lo)) = (0, 5) ∧
    entries ((inverseDirect project).hom.app hi (inverseInput hi)) = (0, 3) := by
  decide

-- Check both factors of the section, using inputs supplied independently of the projection.
example :
    Prod.map entries entries ((forwardDirect sectionArrow).hom.app lo (sectionInput lo)) =
      ((0, 3), (0, 3)) ∧
    Prod.map entries entries ((forwardDirect sectionArrow).hom.app hi (sectionInput hi)) =
      ((0, 1), (0, 1)) ∧
    Prod.map entries entries ((forwardSuccessive sectionArrow).hom.app lo (sectionInput lo)) =
      ((0, 3), (0, 3)) ∧
    Prod.map entries entries ((forwardSuccessive sectionArrow).hom.app hi (sectionInput hi)) =
      ((0, 1), (0, 1)) := by
  decide

example :
    Prod.map entries entries
        ((inverseSuccessive sectionArrow).hom.app lo (inverseSectionInput lo)) =
      ((1, 0), (1, 0)) ∧
    Prod.map entries entries
        ((inverseSuccessive sectionArrow).hom.app hi (inverseSectionInput hi)) =
      ((5, 0), (5, 0)) ∧
    Prod.map entries entries ((inverseDirect sectionArrow).hom.app lo (inverseSectionInput lo)) =
      ((1, 0), (1, 0)) ∧
    Prod.map entries entries ((inverseDirect sectionArrow).hom.app hi (inverseSectionInput hi)) =
      ((5, 0), (5, 0)) := by
  decide

private def kernelPoint : Pair (stage lo) := (0, Matrix.single 1 0 1)
private def zeroPoint : Pair (stage lo) := 0

example : kernelPoint ≠ zeroPoint := by
  intro h
  have bad := congrArg (fun x : Pair (stage lo) ↦ x.2 1 0) h
  exact (by decide : (1 : ZMod 6) ≠ 0) bad

-- Equality here is of the whole image matrix, not just of two entries.
example :
    (forwardDirect project).hom.app lo kernelPoint = (forwardDirect project).hom.app lo zeroPoint ∧
    (forwardSuccessive project).hom.app lo kernelPoint =
      (forwardSuccessive project).hom.app lo zeroPoint ∧
    (inverseSuccessive project).hom.app lo kernelPoint =
      (inverseSuccessive project).hom.app lo zeroPoint ∧
    (inverseDirect project).hom.app lo kernelPoint = (inverseDirect project).hom.app lo zeroPoint :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem split : sectionArrow ≫ project = 𝟙 (bundle Mat) := by
  ext j x
  rfl

-- Functoriality preserves the actual supplied section; the computations above do not use this.
example : direct.map sectionArrow ≫ direct.map project = 𝟙 (direct.obj (bundle Mat)) := by
  rw [← direct.map_comp, split, direct.map_id]

example : successive.map sectionArrow ≫ successive.map project =
    𝟙 (successive.obj (bundle Mat)) := by
  rw [← successive.map_comp, split, successive.map_id]

end RingTransportSplitProjectionTest
