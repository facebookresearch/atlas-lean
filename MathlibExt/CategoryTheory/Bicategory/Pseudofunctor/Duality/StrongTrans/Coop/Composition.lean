/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Coop
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransExt

/-!
# Composition compatibility for `coop` on strong transformations

`coop (η ≫ θ) = coop θ ≫ coop η`.  The `co` analogue is `rfl`; the `coop` analogue is not,
because `Coop`'s reversed 1-cell composition re-brackets the five-factor composite that is
`vcomp`'s naturality.  The two sides agree on `app` by `rfl` and on `naturality` up to
associator rebracketing, closed by `Category.assoc`.

Isolates `coop_comp_naturality` as a stated rewrite so that downstream equivalence
transports can use it as a motive-correct lemma.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Category

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F G H : A ⥤ᵖ D}

-- The naturality half of `coop_comp`, isolated so that it can be used as a stated rewrite.
-- Its two sides have definitionally equal but syntactically different types; stating it as an
-- `Eq` between `.hom`s pins them to one type and makes `rw` motive-correct.
theorem coop_comp_naturality (η : F ⟶ G) (θ : G ⟶ H) {a b : Coop A} (f : a ⟶ b) :
    ((coop (η ≫ θ)).naturality f).hom = ((coop θ ≫ coop η).naturality f).hom := by
  have h1 : ((coop (η ≫ θ)).naturality f).hom
      = (α_ (F.map (Coop.toB f)) (η.app (Coop.unob a)) (θ.app (Coop.unob a))).inv ≫
          (η.naturality (Coop.toB f)).hom ▷ θ.app (Coop.unob a) ≫
          (α_ (η.app (Coop.unob b)) (G.map (Coop.toB f)) (θ.app (Coop.unob a))).hom ≫
          η.app (Coop.unob b) ◁ (θ.naturality (Coop.toB f)).hom ≫
          (α_ (η.app (Coop.unob b)) (θ.app (Coop.unob b)) (H.map (Coop.toB f))).inv := rfl
  have h2 : ((coop θ ≫ coop η).naturality f).hom
      = ((((α_ (F.map (Coop.toB f)) (η.app (Coop.unob a)) (θ.app (Coop.unob a))).inv ≫
            (η.naturality (Coop.toB f)).hom ▷ θ.app (Coop.unob a))
            ≫ (α_ (η.app (Coop.unob b)) (G.map (Coop.toB f)) (θ.app (Coop.unob a))).hom)
            ≫ η.app (Coop.unob b) ◁ (θ.naturality (Coop.toB f)).hom)
            ≫ (α_ (η.app (Coop.unob b)) (θ.app (Coop.unob b)) (H.map (Coop.toB f))).inv := rfl
  rw [h1, h2]
  simp only [Category.assoc] <;> rfl

-- `coop` reverses vertical composition of strong transformations.
-- Not `rfl`, unlike `co_comp`; components agree and naturality differs only by re-bracketing.
theorem coop_comp (η : F ⟶ G) (θ : G ⟶ H) : coop (η ≫ θ) = coop θ ≫ coop η :=
  ext' rfl (fun {a b} f =>
    heq_of_eq (Iso.ext (coop_comp_naturality η θ f)))

end Pseudofunctor.StrongTrans

end CategoryTheory
