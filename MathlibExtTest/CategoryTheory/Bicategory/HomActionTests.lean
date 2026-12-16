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

import MathlibExt.CategoryTheory.Bicategory.HomAction
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Hom-action public-contract tests

Consumer-facing public-contract coverage for the canonical
`HomAction.leftAction` / `HomAction.rightAction`: action objects
with local-instance installation/inference and simp-contract
consumption, both 2-cell orientations, associator/unitor directions,
endpoint identities, absence of global instances, and one standard
`ModObj` bridge smoke test. Each check applies a public declaration
directly; interior coherence proofs and module layers receive no
dedicated checks.
-/

namespace CategoryTheory
namespace Bicategory
namespace HomActionTests

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y a : B}

/-- Left action object is precomposition, via its simp contract. -/
example (t : CategoryTheory.EndMonoidal x) (r : x ⟶ y) :
    (CategoryTheory.Bicategory.HomAction.leftAction x y).actionObj t r = t ≫ r := by
  simp

/-- Left action of an acting 2-cell is right whiskering. -/
example {t t' : CategoryTheory.EndMonoidal x} (f : t ⟶ t') (r : x ⟶ y) :
    (CategoryTheory.Bicategory.HomAction.leftAction x y).actionHomLeft f r =
      CategoryTheory.Bicategory.whiskerRight f r :=
  rfl

/-- Left action of an acted 2-cell is left whiskering. -/
example (t : CategoryTheory.EndMonoidal x) {r s : x ⟶ y} (g : r ⟶ s) :
    (CategoryTheory.Bicategory.HomAction.leftAction x y).actionHomRight t g =
      CategoryTheory.Bicategory.whiskerLeft t g :=
  rfl

/-- Left associator is the bicategorical associator. -/
example (t t' : CategoryTheory.EndMonoidal x) (r : x ⟶ y) :
    (CategoryTheory.Bicategory.HomAction.leftAction x y).actionAssocIso t t' r =
      CategoryTheory.Bicategory.associator t t' r :=
  rfl

/-- Left unitor is the bicategorical left unitor. -/
example (r : x ⟶ y) :
    (CategoryTheory.Bicategory.HomAction.leftAction x y).actionUnitIso r =
      CategoryTheory.Bicategory.leftUnitor r :=
  rfl

/-- Left acted-identity collapses at the endpoint. -/
example (t : CategoryTheory.EndMonoidal x) (r : x ⟶ y) :
    (CategoryTheory.Bicategory.HomAction.leftAction x y).actionHomRight t (𝟙 r) =
      𝟙 (t ≫ r) :=
  CategoryTheory.Bicategory.whiskerLeft_id t r

/-- Left acting-identity collapses at the endpoint. -/
example (t : CategoryTheory.EndMonoidal x) (r : x ⟶ y) :
    (CategoryTheory.Bicategory.HomAction.leftAction x y).actionHomLeft (𝟙 t) r =
      𝟙 (t ≫ r) :=
  CategoryTheory.Bicategory.id_whiskerRight t r

/-- Right action object is postcomposition, via its simp contract. -/
example (l : a ⟶ x) (t : CategoryTheory.EndMonoidal x) :
    (CategoryTheory.Bicategory.HomAction.rightAction a x).actionObj l t = l ≫ t := by
  simp

/-- Right action of an acting 2-cell is left whiskering. -/
example (l : a ⟶ x) {t t' : CategoryTheory.EndMonoidal x} (g : t ⟶ t') :
    (CategoryTheory.Bicategory.HomAction.rightAction a x).actionHomRight l g =
      CategoryTheory.Bicategory.whiskerLeft l g :=
  rfl

/-- Right action of an acted 2-cell is right whiskering. -/
example {l m : a ⟶ x} (f : l ⟶ m) (t : CategoryTheory.EndMonoidal x) :
    (CategoryTheory.Bicategory.HomAction.rightAction a x).actionHomLeft f t =
      CategoryTheory.Bicategory.whiskerRight f t :=
  rfl

/-- Right associator is the inverse bicategorical associator. -/
example (l : a ⟶ x) (t t' : CategoryTheory.EndMonoidal x) :
    (CategoryTheory.Bicategory.HomAction.rightAction a x).actionAssocIso l t t' =
      (CategoryTheory.Bicategory.associator l t t').symm :=
  rfl

/-- Right unitor is the bicategorical right unitor. -/
example (l : a ⟶ x) :
    (CategoryTheory.Bicategory.HomAction.rightAction a x).actionUnitIso l =
      CategoryTheory.Bicategory.rightUnitor l :=
  rfl

/-- Left action is a named definition, not a global instance. -/
example :
    CategoryTheory.MonoidalCategory.MonoidalLeftAction
      (CategoryTheory.EndMonoidal x) (x ⟶ y) := by
  fail_if_success infer_instance
  exact CategoryTheory.Bicategory.HomAction.leftAction x y

/-- Right action is a named definition, not a global instance. -/
example :
    CategoryTheory.MonoidalCategory.MonoidalRightAction
      (CategoryTheory.EndMonoidal x) (a ⟶ x) := by
  fail_if_success infer_instance
  exact CategoryTheory.Bicategory.HomAction.rightAction a x

-- Local-instance ergonomics: both hom actions resolve locally, with no global attribute.
attribute [local instance] CategoryTheory.Bicategory.HomAction.leftAction
  CategoryTheory.Bicategory.HomAction.rightAction

/-- Both hom actions install locally and resolve by inference. -/
example :
    CategoryTheory.MonoidalCategory.MonoidalLeftAction
      (CategoryTheory.EndMonoidal x) (x ⟶ y) ×
      CategoryTheory.MonoidalCategory.MonoidalRightAction
        (CategoryTheory.EndMonoidal x) (a ⟶ x) :=
  ⟨inferInstance, inferInstance⟩

/-- Left action feeds the standard module-object API. -/
example (t : CategoryTheory.EndMonoidal x) [CategoryTheory.MonObj t] (r : x ⟶ y)
    (h : @CategoryTheory.ModObj (CategoryTheory.EndMonoidal x) _ _ (x ⟶ y) _
      (CategoryTheory.Bicategory.HomAction.leftAction x y) t _ r) :
    (t ≫ r ⟶ r) :=
  h.smul

end HomActionTests
end Bicategory
end CategoryTheory
