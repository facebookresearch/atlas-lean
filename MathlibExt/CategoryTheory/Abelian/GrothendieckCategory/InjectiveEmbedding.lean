/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Adapted from AxiomMath/Stacks, retaining the original mathematical proof and source credits.
Reference: StacksFrontier/CategoryTheory/Preadditive/Injective/GrothendieckFunctorial.lean
Revision: ea58435651f8d008abd1b5ec5e534e75a56957bb
https://github.com/AxiomMath/Stacks
Released under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Original contributors are credited by the pinned reference; port by Toskua.
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import MathlibExt.CategoryTheory.Limits.Shapes.ZeroObjectArrowFunctors

/-!
# Grothendieck abelian categories have functorial injective embeddings

A Grothendieck abelian category has functorial injective embeddings in the sense of
[Stacks, Tag 0139]: there is an endofunctor `J` with injective values and a natural
monomorphism `𝟭 ⟶ J`.

## Main definitions

* `CategoryTheory.IsGrothendieckAbelian.FunctorialEmbedding.embedding` is the endofunctor `J : C ⥤
  C`.
* `CategoryTheory.IsGrothendieckAbelian.FunctorialEmbedding.unit` is the natural monomorphism `𝟭 C ⟶
  J`.
* `CategoryTheory.IsGrothendieckAbelian.FunctorialEmbedding.injectiveEmbedding` is the same datum
  with `J` landing in
  `InjectiveObject C`, the shape in which [Stacks, Tag 0141] consumes it.

## Main results

* `CategoryTheory.IsGrothendieckAbelian.FunctorialEmbedding.exists_functorial_injective_embedding`:
  a Grothendieck abelian
  category
  has an endofunctor with injective values and a natural componentwise monomorphism.

## Implementation notes

Mathlib's proof that a Grothendieck abelian category has enough injectives
(`CategoryTheory.IsGrothendieckAbelian.enoughInjectives`) is *already functorial*,
although it is not recorded as such.  It proceeds by the small object argument applied
to the inclusions of subobjects of a separator, and the small object argument is
packaged in Mathlib as `HasFunctorialFactorization`, whose underlying datum
`FunctorialFactorizationData` has as its first two fields a functor `Z : Arrow C ⥤ C`
and a *natural* transformation `i : Arrow.leftFunc ⟶ Z`.  The transfinite choices made
along the way (`IsGrothendieckAbelian.generatingMonomorphisms.largerSubobject` uses
`Exists.choose`) are confined to the proofs of the *propositions*
`generatingMonomorphisms_rlp`, `HasSmallObjectArgument` and `llp_rlp_monomorphisms`;
the data itself is choice-free apart from the single global `Nonempty.some` picking one
functorial factorization once and for all.

The existing `CategoryTheory.originalTerminalArrowFunctor (isZero_zero C)` sends `X`
to the unique arrow `X ⟶ 0`. Precomposing the native factorization functor with
it gives `J`; injectivity of the values is Mathlib's instance for
`monoMapFactorizationDataRlp (0 : X ⟶ 0)`, and the natural monomorphism is `i`
whiskered along it.

The injectivity proof uses a type-directed `inferInstanceAs` after identifying the
unique arrow into zero with the zero morphism.

## References

* [Stacks Project, Tag 0139](https://stacks.math.columbia.edu/tag/0139)
* [Stacks Project, Tag 079H](https://stacks.math.columbia.edu/tag/079H)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open scoped ZeroObject

universe w v u

namespace CategoryTheory.IsGrothendieckAbelian.FunctorialEmbedding

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- The functorial injective embedding of [Stacks, Tag 0139]: an endofunctor of `C` whose
values are injective objects, obtained by factoring the original terminal arrows as
monomorphisms followed by maps with the right lifting property. -/
noncomputable def embedding : C ⥤ C :=
  originalTerminalArrowFunctor (isZero_zero C) ⋙
    (functorialFactorizationData (monomorphisms C) (monomorphisms C).rlp).Z

/-- The values of `CategoryTheory.IsGrothendieckAbelian.FunctorialEmbedding.embedding` are injective
objects. -/
theorem injective_embedding_obj (X : C) : Injective ((embedding C).obj X) := by
  have hzero : (isZero_zero C).from_ X = (0 : X ⟶ (0 : C)) :=
    (isZero_zero C).eq_of_tgt _ _
  change Injective
    ((functorialFactorizationData (monomorphisms C) (monomorphisms C).rlp).Z.obj
      (Arrow.mk ((isZero_zero C).from_ X)))
  rw [hzero]
  exact inferInstanceAs (Injective
    (IsGrothendieckAbelian.monoMapFactorizationDataRlp (0 : X ⟶ 0)).Z)

/-- Each value of the single canonical embedding functor is an injective object. -/
instance (X : C) : Injective ((embedding C).obj X) := injective_embedding_obj C X

/-- The natural embedding of the identity functor into
  `CategoryTheory.IsGrothendieckAbelian.FunctorialEmbedding.embedding`. -/
noncomputable def unit : 𝟭 C ⟶ embedding C where
  app X := (functorialFactorizationData (monomorphisms C) (monomorphisms C).rlp).i.app
    ((originalTerminalArrowFunctor (isZero_zero C)).obj X)
  naturality _ _ f :=
    (functorialFactorizationData (monomorphisms C) (monomorphisms C).rlp).i.naturality
      ((originalTerminalArrowFunctor (isZero_zero C)).map f)

/-- `CategoryTheory.IsGrothendieckAbelian.FunctorialEmbedding.unit` is a monomorphism at every
object. -/
theorem mono_unit_app (X : C) : Mono ((unit C).app X) :=
  (functorialFactorizationData (monomorphisms C) (monomorphisms C).rlp).hi _

/-- Every component of the single canonical embedding unit is monic. -/
instance (X : C) : Mono ((unit C).app X) := mono_unit_app C X

/-- A Grothendieck abelian category has an actual functorial injective embedding:
an endofunctor with injective values and a natural componentwise monomorphism into it. -/
theorem exists_functorial_injective_embedding :
    ∃ (J : C ⥤ C) (η : 𝟭 C ⟶ J),
      (∀ X : C, Mono (η.app X)) ∧ (∀ X : C, Injective (J.obj X)) :=
  ⟨embedding C, unit C, mono_unit_app C, injective_embedding_obj C⟩

/-- `CategoryTheory.IsGrothendieckAbelian.FunctorialEmbedding.embedding` with its values regarded as
objects of
  `InjectiveObject C`.
This is the shape in which [Stacks, Tag 0141] consumes the datum. -/
noncomputable def injectiveEmbedding : C ⥤ InjectiveObject C :=
  ObjectProperty.lift _ (embedding C) (injective_embedding_obj C)

/-- The natural embedding of the identity functor into
  `CategoryTheory.IsGrothendieckAbelian.FunctorialEmbedding.injectiveEmbedding`,
read in `C` through the inclusion of the injective objects. -/
noncomputable def injectiveEmbeddingUnit :
    𝟭 C ⟶ injectiveEmbedding C ⋙ InjectiveObject.ι C :=
  unit C

/-- `CategoryTheory.IsGrothendieckAbelian.FunctorialEmbedding.injectiveEmbeddingUnit` is a
monomorphism at every
  object. -/
theorem mono_injectiveEmbeddingUnit_app (X : C) :
    Mono ((injectiveEmbeddingUnit C).app X) := mono_unit_app C X

end CategoryTheory.IsGrothendieckAbelian.FunctorialEmbedding
