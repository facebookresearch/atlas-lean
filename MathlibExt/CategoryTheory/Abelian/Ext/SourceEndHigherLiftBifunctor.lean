/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndHigherCoefficientLifting
public import MathlibExt.CategoryTheory.Preadditive.FunctorEnd

/-!
# Actual higher lift-quotient coordinates in both variables

The higher projection-lift quotient coordinates are additive functors in the
opposite source coefficient category. Original short-complex maps give their
natural transformations, hence a coordinate bifunctor. These use native Ext
precomposition and the existing SourceEnd target functor, without a new Ext
or source-action factory. The canonical FunctorEnd reader retains the actual
source endomorphism action on every higher quotient class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceEnd

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (M : C) (S : ShortComplex C) (n : ℕ)

/-- **Actual source-coefficient quotient maps retain addition of original source morphisms.**
For actual `M,S,n,u,v:M'→M,q`, native Ext source addition gives the sum of the
two original higher quotient images, with no scalar map between End rings assumed.

Source: native degree-zero Ext addition, Yoneda addition, and actual quotient representatives.
-/
theorem shortExactLiftSourceMap_add
    {M' : C} (u v : M' ⟶ M) (q : shortExactLiftQuotient M S n) :
    shortExactLiftSourceMap M S n (u + v) q =
      shortExactLiftSourceMap M S n u q + shortExactLiftSourceMap M S n v q := by
  refine Quotient.inductionOn' q ?_
  intro α
  change ((functor M' n).map S.g).hom.range.mkQ ((Ext.mk₀ (u + v)).comp α (zero_add n)) =
    ((functor M' n).map S.g).hom.range.mkQ ((Ext.mk₀ u).comp α (zero_add n)) +
      ((functor M' n).map S.g).hom.range.mkQ ((Ext.mk₀ v).comp α (zero_add n))
  rw [Ext.mk₀_add, Ext.add_comp]
  exact map_add _ _ _

/-- **Actual higher target-lift quotient coordinates form an opposite-source functor.**
For actual `S,n`, an opposite source object `op M` has the additive underlying
group of its canonical SourceEnd quotient; maps are the original native source precompositions.

Source: actual source-coefficient quotient maps and proved identity/composition laws.
-/
def shortExactLiftSourceFunctor : Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj M := AddCommGrpCat.of (shortExactLiftQuotient M.unop S n)
  map u := AddCommGrpCat.ofHom (shortExactLiftSourceMap _ S n u.unop)
  map_id M := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    exact shortExactLiftSourceMap_id M.unop S n
  map_comp {M N P} u v := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    exact shortExactLiftSourceMap_comp M.unop S n u.unop v.unop

/-- **The actual higher opposite-source quotient-coordinate functor is additive.**
For actual `S,n`, addition of the original opposite source morphisms retains
native Ext precomposition addition on each original higher quotient class.

Source: earned additive source-coefficient quotient-map law.
-/
instance shortExactLiftSourceFunctor_additive : (shortExactLiftSourceFunctor S n).Additive where
  map_add {M N u v} := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    exact shortExactLiftSourceMap_add M.unop S n u.unop v.unop

/-- **Original short-complex maps give natural transformations of actual higher
source coordinates.**
For actual `n,φ:S→T`, each source object uses the original third-arrow quotient
map, and the two actual native source/target routes commute.

Source: earned original quotient maps and actual source-coefficient naturality.
-/
def shortExactLiftSourceTransformation
    {T : ShortComplex C} (φ : S ⟶ T) :
    shortExactLiftSourceFunctor S n ⟶ shortExactLiftSourceFunctor T n where
  app M := AddCommGrpCat.ofHom (shortExactLiftQuotientMap M.unop φ n).toAddMonoidHom
  naturality {M N} u := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro q
    exact (shortExactLiftSourceMap_naturality M.unop S n u.unop φ q).symm

/-- **Actual higher lift quotient coordinates form an original-complex/opposite-source bifunctor.**
For degree `n`, the original short complex supplies the projection-lift image,
while the opposite source category supplies native Ext precomposition of its quotient coordinates.

Source: earned source-coordinate functors and original natural quotient transformations.
-/
def shortExactLiftBifunctor : ShortComplex C ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj S := shortExactLiftSourceFunctor S n
  map φ := shortExactLiftSourceTransformation _ n φ
  map_id S := by
    apply NatTrans.ext
    funext M
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    exact shortExactLiftQuotientMap_id M.unop n S
  map_comp {S T U} φ ψ := by
    apply NatTrans.ext
    funext M
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    exact shortExactLiftQuotientMap_comp M.unop n φ ψ

/-- **The canonical source-functor End reader retains actual higher quotient precomposition.**
For actual `M,S,n,f:M→M,q`, public `mapEndRingHom` at `op M` uses the original
opposite endomorphism and gives the actual source-coefficient quotient map of `f`.

Source: canonical public FunctorEnd and the actual opposite-source quotient-coordinate functor.
-/
theorem shortExactLiftSourceFunctor_End_value
    (f : M ⟶ M) (q : shortExactLiftQuotient M S n) :
    ((shortExactLiftSourceFunctor S n).mapEndRingHom (Opposite.op M) (End.of f.op)).asHom.hom q =
      shortExactLiftSourceMap M S n f q := rfl

end CategoryTheory.Abelian.Ext.SourceEnd
