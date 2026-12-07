/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransComponentTransportIso

/-!
# Literal component normalization with the same original naturality squares

An actual equality from each original component to its prescribed spelling
gives the complete component-transport modification Iso. If the original
naturality two-cell is heterogeneously equal to a prescribed square, the
normalized strong transformation has exactly that square as its forward
naturality. All identities and compositors come from the same original
strong transformation.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

private theorem equalitySquare {B : Type uB} [Bicategory.{wB, vB} B]
    {x x' y y' : B} (u : x ⟶ x') (v : y ⟶ y')
    {p p' : x ⟶ y} {q q' : x' ⟶ y'} (hp : p = p') (hq : q = q')
    (s : u ≫ q ⟶ p ≫ v) (t : u ≫ q' ⟶ p' ≫ v) (hs : HEq s t) :
    u ◁ CategoryTheory.eqToHom hq.symm ≫ s ≫ CategoryTheory.eqToHom hp ▷ v = t := by
  cases hp
  cases hq
  have hst : s = t := eq_of_heq hs
  cases hst
  simp

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {F G : A ⥤ᵖ B} (η : F ⟶ G)
  (c : ∀ a, F.obj a ⟶ G.obj a) (h : ∀ a, η.app a = c a)

/-- The same complete original strong transformation with its actual equality-normalized components. -/
def equalityComponent : F ⟶ G :=
  componentTransport η c (fun a => eqToIso (h a).symm)

/-- The prescribed component spelling is literal. -/
theorem equalityComponent_app (a : A) : (equalityComponent η c h).app a = c a := rfl

/-- The complete modification Iso retains the same original strong transformation. -/
def equalityComponentIso : equalityComponent η c h ≅ η :=
  componentTransportIso η c (fun a => eqToIso (h a).symm)

/-- The normalized naturality is exactly the prescribed original square after its actual whole readback. -/
theorem equalityComponent_naturality_hom {a b : A} (f : a ⟶ b)
    (t : F.map f ≫ c b ⟶ c a ≫ G.map f)
    (ht : HEq (η.naturality f).hom t) :
    ((equalityComponent η c h).naturality f).hom = t := by
  change F.map f ◁ CategoryTheory.eqToHom (h b).symm ≫
    (η.naturality f).hom ≫ CategoryTheory.eqToHom (h a) ▷ G.map f = t
  exact equalitySquare (F.map f) (G.map f) (h a) (h b) (η.naturality f).hom t ht

end CategoryTheory.Pseudofunctor.StrongTrans
