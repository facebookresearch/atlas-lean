/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.Elements.SliceEquivalence
public import Mathlib.CategoryTheory.Sites.Over

/-!
# The site of elements of a representable presheaf

For a presheaf `A : Cᵒᵖ ⥤ Type w` with a representation `e : A.RepresentableBy X`, with the value
universe `w` independent of the universes of `C`, the category `A.Elementsᵒᵖ` is equivalent to
`Over X` by `Functor.RepresentableBy.elementsOpEquivalence e`: an element `a ∈ A(Y)` goes to
`e.homEquiv.symm a : Y ⟶ X`. For a Grothendieck topology `J` on `C`, this equivalence identifies
`J.elements A` with `J.over X`, so sheaves on the two sites with values in any category are
equivalent through `Equivalence.sheafCongr`.

For a sheaf `A`, `Sheaf.overEquivOver A e : Over A ≌ Sheaf (J.over X) (Type w)` is the composite of
`Sheaf.overEquivElements A` with that comparison. No subcanonicity is assumed; for a subcanonical
`J`, `J.yoneda.obj X` with `Functor.RepresentableBy.yoneda X` is one instance.

## References

* [Stacks Project, Lemma 7.25.4 (Tag 00Y1)](https://stacks.math.columbia.edu/tag/00Y1): for an
  object `U` of a site `C`, the category of sheaves on `C/U` is equivalent to the slice over the
  sheafification of `h_U` of the category of sheaves on `C`. Here the represented presheaf is
  itself a sheaf, so no sheafification occurs.
-/

@[expose] public section

namespace CategoryTheory

open Opposite

universe w v u

variable {C : Type u} [Category.{v} C] {A : Cᵒᵖ ⥤ Type w} {X : C}

namespace Functor.RepresentableBy

open Functor.Elements

variable (e : A.RepresentableBy X)

/-- For a representation `e : A.RepresentableBy X` of `A : Cᵒᵖ ⥤ Type w`, the equivalence
`A.Elementsᵒᵖ ≌ Over X`. Its functor sends an element `a ∈ A(Y)` to `e.homEquiv.symm a : Y ⟶ X`
and an arrow to its underlying arrow of `C`; its inverse sends `f : Y ⟶ X` to the element
`e.homEquiv f ∈ A(Y)` and an arrow `g` over `X` to `g.left`. Its unit and counit have identity
underlying arrows. -/
@[implicit_reducible]
def elementsOpEquivalence : A.Elementsᵒᵖ ≌ Over X where
  functor :=
    { obj U := Over.mk (e.homEquiv.symm U.unop.val)
      map {U V} g := Over.homMk ((π A).leftOp.map g) (by
        simp only [Over.mk_hom, e.comp_homEquiv_symm]
        exact congrArg e.homEquiv.symm g.unop.map_val) }
  inverse :=
    { obj f := op (A.elementsMk (op f.left) (e.homEquiv f.hom))
      map {f g} h := (homMk h.left.op (by
        simp only [← e.homEquiv_comp, Over.w])).op }
  unitIso := NatIso.ofComponents (fun U ↦ (isoMk (x := (A.elementsMk (op U.unop.obj.unop)
      (e.homEquiv (e.homEquiv.symm U.unop.val)))) (y := U.unop) (Iso.refl _) (by simp)).op)
  counitIso := NatIso.ofComponents (fun f ↦ Over.isoMk (Iso.refl _) (by simp))

/-- The functor of `e.elementsOpEquivalence` sends `U` to `Over.mk (e.homEquiv.symm U.unop.val)`.
-/
@[simp]
lemma elementsOpEquivalence_functor_obj (U : A.Elementsᵒᵖ) :
    (e.elementsOpEquivalence.functor.obj U) = Over.mk (e.homEquiv.symm U.unop.val) :=
  rfl

/-- The inverse of `e.elementsOpEquivalence` sends `f : Over X` to the element
`e.homEquiv f.hom` of `A` over `f.left`. -/
@[simp]
lemma elementsOpEquivalence_inverse_obj (f : Over X) :
    e.elementsOpEquivalence.inverse.obj f = op (A.elementsMk (op f.left) (e.homEquiv f.hom)) :=
  rfl

/-- The inverse of `elementsOpEquivalence e` followed by the projection of the site of elements is
the forgetful functor `Over.forget X`. -/
lemma elementsOpEquivalence_inverse_comp_π :
    e.elementsOpEquivalence.inverse ⋙ (π A).leftOp = Over.forget X :=
  rfl

variable (J : GrothendieckTopology C)

/-- For a representation `e : A.RepresentableBy X` and a Grothendieck topology `J` on `C`, a sieve
`S` on `f : Over X` covers for `J.over X` exactly when its image under the inverse of
`e.elementsOpEquivalence` covers for `J.elements A`. -/
lemma elementsOpEquivalence_inverse_functorPushforward_mem_iff {f : Over X} (S : Sieve f) :
    S.functorPushforward e.elementsOpEquivalence.inverse ∈ J.elements A _ ↔ S ∈ J.over X f := by
  rw [GrothendieckTopology.mem_elements_iff, GrothendieckTopology.mem_over_iff,
    Sieve.elementsEquiv_apply, ← Sieve.functorPushforward_comp]
  rfl

instance : e.elementsOpEquivalence.inverse.IsDenseSubsite (J.over X) (J.elements A) where
  functorPushforward_mem_iff := elementsOpEquivalence_inverse_functorPushforward_mem_iff e J _

end Functor.RepresentableBy

namespace Sheaf

variable {J : GrothendieckTopology C} (A : Sheaf J (Type w)) (e : A.obj.RepresentableBy X)

/-- For a sheaf `A : Sheaf J (Type w)` with a representation `e : A.obj.RepresentableBy X`, the
equivalence `Over A ≌ Sheaf (J.over X) (Type w)`: the composite of `overEquivElements A` with the
equivalence of sheaf categories induced by `e.elementsOpEquivalence`. Its functor sends `M` to the
sheaf whose value at `f : Y ⟶ X` is the fiber `{x : M.left.obj.obj (op Y) // M.hom.hom.app _ x =
e.homEquiv f}`. -/
@[implicit_reducible]
def overEquivOver : Over A ≌ Sheaf (J.over X) (Type w) :=
  (overEquivElements A).trans
    (e.elementsOpEquivalence.sheafCongr (J.elements A.obj) (J.over X) (Type w))

/-- The value of `(overEquivOver A e).functor.obj M` at `f : Y ⟶ X` is the fiber of `M.hom` over
the element `e.homEquiv f`. -/
lemma overEquivOver_functor_obj_obj_obj (M : Over A) (f : Over X) :
    ((overEquivOver A e).functor.obj M).obj.obj (op f) =
      {x : M.left.obj.obj (op f.left) // M.hom.hom.app _ x = e.homEquiv f.hom} :=
  rfl

/-- The value at `Y` of the total sheaf of `F : Sheaf (J.over X) (Type w)` under
`(overEquivOver A e).inverse` is `Σ a : A.obj.obj Y, F.obj.obj (op (Over.mk (e.homEquiv.symm a)))`.
-/
lemma overEquivOver_inverse_obj_left_obj_obj (F : Sheaf (J.over X) (Type w)) (Y : Cᵒᵖ) :
    ((overEquivOver A e).inverse.obj F).left.obj.obj Y =
      ((a : A.obj.obj Y) × F.obj.obj (op (Over.mk (e.homEquiv.symm a)))) :=
  rfl

end Sheaf

end CategoryTheory
