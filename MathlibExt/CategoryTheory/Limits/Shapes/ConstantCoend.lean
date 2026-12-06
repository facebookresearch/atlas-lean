/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# The actual coend of a constant first variable at a terminal scalar

The original coend relation and terminal scalar maps construct both
comparison directions. Every coend generator is the original scalar map
to the terminal object; invertibility is proved by the same relation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
universe uJ vJ uC vC
open CategoryTheory Opposite
namespace CategoryTheory.Limits.ConstantCoend
variable {J : Type uJ} [Category.{vJ} J] {C : Type uC} [Category.{vC} C]
  (F : J ⥤ C) (t : J) (ht : IsTerminal t)

/-- The original first-constant bifunctor retains every scalar map. -/
abbrev diagram : Jᵒᵖ ⥤ J ⥤ C := (Functor.const Jᵒᵖ).obj F

variable [HasCoend (diagram F)]

/-- The actual scalar maps to the terminal object form the complete coend descent. -/
def hom : coend (diagram F) ⟶ F.obj t :=
  coend.desc (fun j => F.map (ht.from j)) (by
    intro i j f
    change 𝟙 (F.obj i) ≫ F.map (ht.from i) = F.map f ≫ F.map (ht.from j)
    rw [Category.id_comp, ← F.map_comp]
    exact congrArg F.map (ht.hom_ext _ _))

/-- The terminal scalar comparison keeps each original included coend generator. -/
theorem hom_ι (j : J) :
    coend.ι (diagram F) j ≫ hom F t ht = F.map (ht.from j) :=
  coend.ι_desc _ _ j

/-- Both comparison directions are constructed from the original coend and terminal scalar. -/
def iso : coend (diagram F) ≅ F.obj t where
  hom := hom F t ht
  inv := coend.ι (diagram F) t
  hom_inv_id := by
    apply coend.hom_ext
    intro j
    rw [← Category.assoc, hom_ι, Category.comp_id]
    have h := coend.condition (diagram F) (ht.from j)
    change 𝟙 (F.obj j) ≫ coend.ι (diagram F) j =
      F.map (ht.from j) ≫ coend.ι (diagram F) t at h
    simpa only [Category.id_comp] using h.symm
  inv_hom_id := by
    rw [hom_ι]
    have h : ht.from t = 𝟙 t := ht.hom_ext _ _
    rw [h, F.map_id]

/-- The constructed isomorphism has the original terminal scalar map on every generator. -/
theorem iso_hom_ι (j : J) :
    coend.ι (diagram F) j ≫ (iso F t ht).hom = F.map (ht.from j) :=
  hom_ι F t ht j

end CategoryTheory.Limits.ConstantCoend
