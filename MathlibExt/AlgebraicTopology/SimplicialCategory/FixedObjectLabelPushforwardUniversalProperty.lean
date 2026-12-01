/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectLabelPushforwardInterpretation

/-!
# Extension and restriction for label pushforward

For an arbitrary `a : A → O`, `C : FixedObjects A`, and `D : FixedObjects O`, fixed-label maps from
the pushforward of `C` to `D` correspond bijectively to maps from `C` to the restriction of `D`. The
bijection is restriction along the unit, with inverse given by the presentation extension. No
injectivity condition on `a` is needed.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.LabelPushforward

variable {A O : Type u} (a : A → O) (C : FixedObjects A)
variable {D : FixedObjects O}

/--
For `F : C ⟶ LabelRestriction.object a D`, any map `G : object a C ⟶ D` satisfying `unit a C ≫
LabelRestriction.map a G = F` equals `desc a C F`.
-/
theorem desc_unique (F : C ⟶ LabelRestriction.object a D) (G : object a C ⟶ D)
    (h : unit a C ≫ LabelRestriction.map a G = F) : G = desc a C F := by
  apply Presentations.generators_ext (quiver a C) (relations a C)
  intro x y
  rw [generator_desc]
  ext q g
  rcases g with ⟨s, t, hs, ht, c⟩
  cases hs
  cases ht
  have hh := congrArg (fun k : C ⟶ LabelRestriction.object a D => homMap k s t) h
  rw [homMap_comp, homMap_unit, LabelRestriction.homMap_map] at hh
  exact congrArg (fun k => k.app q c) hh

/--
For `G : object a C ⟶ D`, extending its restriction along the pushforward unit gives `G`.
-/
theorem desc_unit (G : object a C ⟶ D) :
    desc a C (unit a C ≫ LabelRestriction.map a G) = G :=
  (desc_unique a C _ G rfl).symm

/--
For `D : FixedObjects O`, the bijection between maps from the pushforward of `C` to `D` and maps
from `C` to its restriction along `a`.
-/
def homEquiv (D : FixedObjects O) :
    (object a C ⟶ D) ≃ (C ⟶ LabelRestriction.object a D) where
  toFun G := unit a C ≫ LabelRestriction.map a G
  invFun F := desc a C F
  left_inv := desc_unit a C
  right_inv := unit_desc a C

/--
For `G : object a C ⟶ D`, the forward Hom bijection is `unit a C ≫ LabelRestriction.map a G`.
-/
@[simp]
theorem homEquiv_apply (D : FixedObjects O) (G : object a C ⟶ D) :
    homEquiv a C D G = unit a C ≫ LabelRestriction.map a G := rfl

/--
For `F : C ⟶ LabelRestriction.object a D`, the inverse Hom bijection is the extension `desc a C F`.
-/
@[simp]
theorem homEquiv_symm_apply (D : FixedObjects O) (F : C ⟶ LabelRestriction.object a D) :
    (homEquiv a C D).symm F = desc a C F := rfl

end CategoryTheory.SimplicialEnrichment.FixedObjects.LabelPushforward
