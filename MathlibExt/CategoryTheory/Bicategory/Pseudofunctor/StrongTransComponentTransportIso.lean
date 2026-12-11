/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransComponentTransportCoherence
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-!
# The retained strong transformation has its actual whole modification Iso

The same component comparison Isos used to transport naturality
also form a modification of the complete strong transformations.
Its inverse and both inverse laws are the ordinary modification Iso
construction, with all original components retained.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {F G : A ⥤ᵖ B} (τ : F ⟶ G)
  (c : ∀ a, F.obj a ⟶ G.obj a) (κ : ∀ a, c a ≅ τ.app a)

/-- The actual retained transformation and the same original transformation are related by their whole component
modification Iso. -/
def componentTransportIso : componentTransport τ c κ ≅ τ :=
  isoMk κ (by
    intro a b f
    dsimp only [componentTransport, componentTransportNaturality]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
    cat_disch)

/-- The full modification retains the same forward component comparison. -/
theorem componentTransportIso_hom_app (a : A) :
    (componentTransportIso τ c κ).hom.as.app a = (κ a).hom := rfl

/-- The inverse of `componentTransportIso τ c κ` has component `(κ a).inv` at each object `a`. -/
theorem componentTransportIso_inv_app (a : A) :
    (componentTransportIso τ c κ).inv.as.app a = (κ a).inv := rfl

end CategoryTheory.Pseudofunctor.StrongTrans
