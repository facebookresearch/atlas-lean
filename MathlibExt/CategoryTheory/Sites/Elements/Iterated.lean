/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.Elements.SliceEquivalence
public import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Iterated sites of elements

For presheaves `A B : Cᵒᵖ ⥤ Type w` and `p : B ⟶ A`, the relative fibers of `p` form the presheaf
`(Functor.Elements.overEquivPresheaf A).functor.obj (Over.mk p)` on `A.Elementsᵒᵖ`, whose value at
an element `(X, a)` is `{b : B.obj X // p.app X b = a}`. The equivalence
`Functor.Elements.iteratedEquiv p` identifies `B.Elementsᵒᵖ` with the site of elements of that
presheaf: an element `b ∈ B(X)` goes to the element `⟨b, rfl⟩` over `(X, p.app X b)`.

For a Grothendieck topology `J` on `C`, a sieve covers in the iterated site of elements, for the
topology `(J.elements A).elements _`, exactly when its image covers for `J.elements B`
(`Functor.Elements.iteratedEquiv_inverse_functorPushforward_mem_iff`). Hence the inverse of the
equivalence is a dense subsite, and `Equivalence.sheafCongr` identifies the sheaves on the two
sites with values in any category. This is the analogue for presheaves of Mathlib's
`Over.iteratedSliceEquiv`. No condition on `A`, `B` or `p` is assumed.
-/

@[expose] public section

namespace CategoryTheory

open Opposite

universe w v u

variable {C : Type u} [Category.{v} C] {A B : Cᵒᵖ ⥤ Type w}

namespace Functor.Elements

variable (p : B ⟶ A)

/-- For presheaves `A B : Cᵒᵖ ⥤ Type w` and `p : B ⟶ A`, the equivalence between `B.Elementsᵒᵖ`
and the site of elements of the presheaf of fibers `(overEquivPresheaf A).functor.obj (Over.mk p)`
on `A.Elementsᵒᵖ`. Its functor sends `b ∈ B(X)` to the element `⟨b, rfl⟩` of the fiber over
`(X, p.app X b)`, and an arrow to its image under `(NatTrans.mapElements p).op`; its inverse sends
an element `x` of the fiber over `(X, a)` to `x.1 ∈ B(X)`. Its unit is the identity and its
counit has identity underlying arrows. -/
@[implicit_reducible]
def iteratedEquiv :
    B.Elementsᵒᵖ ≌ ((overEquivPresheaf A).functor.obj (Over.mk p)).Elementsᵒᵖ where
  functor :=
    { obj U := op (((overEquivPresheaf A).functor.obj (Over.mk p)).elementsMk
        (op (op (A.elementsMk U.unop.obj (p.app U.unop.obj U.unop.val)))) ⟨U.unop.val, rfl⟩)
      map {U V} g := (homMk ((NatTrans.mapElements p).op.map g).op
        (Subtype.ext g.unop.map_val)).op }
  inverse :=
    { obj U := op (B.elementsMk U.unop.obj.unop.unop.obj U.unop.val.1)
      map {U V} g := (homMk (x := B.elementsMk V.unop.obj.unop.unop.obj V.unop.val.1)
        (y := B.elementsMk U.unop.obj.unop.unop.obj U.unop.val.1) g.unop.hom.unop.unop.hom
        (congrArg Subtype.val g.unop.map_val)).op }
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents (fun U ↦ (isoMk (x := U.unop)
    (y := ((overEquivPresheaf A).functor.obj (Over.mk p)).elementsMk
      (op (op (A.elementsMk U.unop.obj.unop.unop.obj (p.app _ U.unop.val.1))))
      ⟨U.unop.val.1, rfl⟩)
    (isoMk (x := U.unop.obj.unop.unop)
      (y := A.elementsMk U.unop.obj.unop.unop.obj (p.app _ U.unop.val.1)) (Iso.refl _)
      ((A.map_id_apply _ _).trans U.unop.val.2.symm)).op.op
    (Subtype.ext (B.map_id_apply _ _))).op)
    (fun {U V} g ↦ by
      apply Quiver.Hom.unop_inj
      apply hom_ext
      apply Quiver.Hom.unop_inj
      apply Quiver.Hom.unop_inj
      apply hom_ext
      simp)
  functor_unitIso_comp U := by
    apply Quiver.Hom.unop_inj
    apply hom_ext
    apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    apply hom_ext
    simp

/-- The functor of `iteratedEquiv p` sends `b ∈ B(X)` to `⟨b, rfl⟩` over `(X, p.app X b)`. -/
lemma iteratedEquiv_functor_obj (U : B.Elementsᵒᵖ) :
    (iteratedEquiv p).functor.obj U =
      op (((overEquivPresheaf A).functor.obj (Over.mk p)).elementsMk
        (op (op (A.elementsMk U.unop.obj (p.app U.unop.obj U.unop.val)))) ⟨U.unop.val, rfl⟩) :=
  rfl

/-- The inverse of `iteratedEquiv p` sends an element `x` of the fiber over `(X, a)` to `x.1`. -/
lemma iteratedEquiv_inverse_obj (U : ((overEquivPresheaf A).functor.obj (Over.mk p)).Elementsᵒᵖ) :
    (iteratedEquiv p).inverse.obj U = op (B.elementsMk U.unop.obj.unop.unop.obj U.unop.val.1) :=
  rfl

/-- The inverse of `iteratedEquiv p` followed by the projection of `B.Elementsᵒᵖ` to `C` is the
composite of the projections of the two sites of elements. -/
lemma iteratedEquiv_inverse_comp_π :
    (iteratedEquiv p).inverse ⋙ (π B).leftOp =
      (π ((overEquivPresheaf A).functor.obj (Over.mk p))).leftOp ⋙ (π A).leftOp :=
  rfl

variable (J : GrothendieckTopology C)

/-- For a Grothendieck topology `J` on `C` and `p : B ⟶ A`, a sieve `S` of the site of elements of
`(overEquivPresheaf A).functor.obj (Over.mk p)` covers for `(J.elements A).elements _` exactly
when its image under the inverse of `iteratedEquiv p` covers for `J.elements B`. -/
lemma iteratedEquiv_inverse_functorPushforward_mem_iff
    {U : ((overEquivPresheaf A).functor.obj (Over.mk p)).Elementsᵒᵖ} (S : Sieve U) :
    S.functorPushforward (iteratedEquiv p).inverse ∈ J.elements B _ ↔
      S ∈ (J.elements A).elements ((overEquivPresheaf A).functor.obj (Over.mk p)) U := by
  rw [GrothendieckTopology.mem_elements_iff, GrothendieckTopology.mem_elements_iff,
    GrothendieckTopology.mem_elements_iff, Sieve.elementsEquiv_apply, Sieve.elementsEquiv_apply,
    Sieve.elementsEquiv_apply, ← Sieve.functorPushforward_comp, ← Sieve.functorPushforward_comp]
  rfl

instance : (iteratedEquiv p).inverse.IsDenseSubsite
    ((J.elements A).elements ((overEquivPresheaf A).functor.obj (Over.mk p))) (J.elements B) where
  functorPushforward_mem_iff := iteratedEquiv_inverse_functorPushforward_mem_iff p J _

end Functor.Elements

end CategoryTheory
