/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectLabelPushforwardInterpretation

/-! # The universal property of arbitrary-label enriched pushforward

Fixed-object maps from the presented target are determined by every
source Hom generator. Extending and restricting preserve those
same generators in both directions, with no label-injectivity hypothesis.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.LabelPushforward

variable {A O : Type u} (a : A → O) (C : FixedObjects A)
variable {D : FixedObjects O}

/-- Any fixed-label map G satisfying unit a C ≫ LabelRestriction.map a G = F equals
desc a C F. -/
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

/-- Restricting a target map along the unit and extending it recovers that target map. -/
theorem desc_unit (G : object a C ⟶ D) :
    desc a C (unit a C ≫ LabelRestriction.map a G) = G :=
  (desc_unique a C _ G rfl).symm

/-- The bijection between fixed-label maps from object a C to D and from C to
LabelRestriction.object a D, given by restriction along the unit and presented extension. -/
def homEquiv (D : FixedObjects O) :
    (object a C ⟶ D) ≃ (C ⟶ LabelRestriction.object a D) where
  toFun G := unit a C ≫ LabelRestriction.map a G
  invFun F := desc a C F
  left_inv := desc_unit a C
  right_inv := unit_desc a C

/-- The forward bijection retains the unit followed by restriction. -/
@[simp]
theorem homEquiv_apply (D : FixedObjects O) (G : object a C ⟶ D) :
    homEquiv a C D G = unit a C ≫ LabelRestriction.map a G := rfl

/-- The inverse bijection is the relation-respecting presented extension. -/
@[simp]
theorem homEquiv_symm_apply (D : FixedObjects O) (F : C ⟶ LabelRestriction.object a D) :
    (homEquiv a C D).symm F = desc a C F := rfl

end CategoryTheory.SimplicialEnrichment.FixedObjects.LabelPushforward
