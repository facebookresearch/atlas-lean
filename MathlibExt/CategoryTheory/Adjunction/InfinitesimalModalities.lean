/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Quadruple
public import Mathlib.CategoryTheory.Adjunction.Limits
public import MathlibExt.CategoryTheory.Adjunction.ModalAbsorption
public import MathlibExt.CategoryTheory.Monad.LeftExactModality

/-!
# Reduction, infinitesimal shape and infinitesimal flat from an adjoint quadruple

Let `q : Adjunction.Quadruple L U I V` be an adjoint quadruple `L ⊣ U ⊣ I ⊣ V` with
`L I : R ⥤ C` and `U V : C ⥤ R`. It induces three endofunctors of `C`: the reduction comonad
`U ⋙ L` of `L ⊣ U`, the infinitesimal shape monad `U ⋙ I` of `U ⊣ I` and the infinitesimal flat
comonad `V ⋙ I` of `I ⊣ V`. The composite adjunctions `q.adj₂.comp q.adj₁ : U ⋙ L ⊣ U ⋙ I` and
`q.adj₂.comp q.adj₃ : U ⋙ I ⊣ V ⋙ I` form an adjoint triple of endofunctors, so `U ⋙ I` is both a
left and a right adjoint.

If `I` is fully faithful, then so is `L`, and the three structures are idempotent: the
comultiplication of reduction, the multiplication of infinitesimal shape and the comultiplication
of infinitesimal flat are isomorphisms. The infinitesimal shape monad then gives a left-exact
modality with unit `q.adj₂.unit`. The two overlapping triples `L ⊣ U ⊣ I` and `U ⊣ I ⊣ V` give
the four absorption isomorphisms `(U ⋙ L) ⋙ (U ⋙ I) ≅ U ⋙ I`, `(U ⋙ I) ⋙ (U ⋙ L) ≅ U ⋙ L`,
`(V ⋙ I) ⋙ (U ⋙ I) ≅ V ⋙ I` and `(U ⋙ I) ⋙ (V ⋙ I) ≅ U ⋙ I`, and the unit of `U ⊣ I` is
invertible at an object exactly when the counit of `I ⊣ V` is. If `L` preserves finite products,
so does reduction.

The three endofunctors and their adjoint triple are the ordinary-category form of
`Red ⊣ Π_inf ⊣ ♭_inf = i_! i^* ⊣ i_* i^* ⊣ i_* i^!` in Schreiber, *Differential cohomology in a
cohesive infinity-topos*, arXiv:1310.7930v1, Definition 3.10.1, with `L, U, I, V` in the roles of
`i_!, i^*, i_*, i^!` (Definition 3.5.1). Here the quadruple is an arbitrary adjoint quadruple of
ordinary categories; no topos, cohesion or infinity-categorical structure is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory Functor Limits

namespace CategoryTheory.Adjunction.Quadruple

universe v u v' u'

variable {C : Type u} [Category.{v} C] {R : Type u'} [Category.{v'} R]
  {L I : R ⥤ C} {U V : C ⥤ R} (q : Quadruple L U I V)

/-- The reduction comonad of `L ⊣ U`: functor `U ⋙ L`, counit `q.adj₁.counit` and
comultiplication `whiskerRight (whiskerLeft U q.adj₁.unit) L`. -/
abbrev infinitesimalReduction : Comonad C := q.adj₁.toComonad

/-- The infinitesimal shape monad of `U ⊣ I`: functor `U ⋙ I`, unit `q.adj₂.unit` and
multiplication `whiskerRight (whiskerLeft U q.adj₂.counit) I`. -/
abbrev infinitesimalShape : Monad C := q.adj₂.toMonad

/-- The infinitesimal flat comonad of `I ⊣ V`: functor `V ⋙ I`, counit `q.adj₃.counit` and
comultiplication `whiskerRight (whiskerLeft V q.adj₃.unit) I`. -/
abbrev infinitesimalFlat : Comonad C := q.adj₃.toComonad

/-- The adjunction `U ⋙ L ⊣ U ⋙ I`, the composite `q.adj₂.comp q.adj₁` of `U ⊣ I` and `L ⊣ U`. -/
abbrev reductionShapeAdjunction :
    q.infinitesimalReduction.toFunctor ⊣ q.infinitesimalShape.toFunctor :=
  q.adj₂.comp q.adj₁

/-- The adjunction `U ⋙ I ⊣ V ⋙ I`, the composite `q.adj₂.comp q.adj₃` of `U ⊣ I` and `I ⊣ V`. -/
abbrev shapeFlatAdjunction :
    q.infinitesimalShape.toFunctor ⊣ q.infinitesimalFlat.toFunctor :=
  q.adj₂.comp q.adj₃

/-- The adjoint triple `U ⋙ L ⊣ U ⋙ I ⊣ V ⋙ I` with adjunctions `q.reductionShapeAdjunction` and
`q.shapeFlatAdjunction`. -/
abbrev infinitesimalModalTriple :
    Triple q.infinitesimalReduction.toFunctor q.infinitesimalShape.toFunctor
      q.infinitesimalFlat.toFunctor :=
  ⟨q.reductionShapeAdjunction, q.shapeFlatAdjunction⟩

/-- The reduction functor `U ⋙ L` is a left adjoint, of `U ⋙ I`. -/
instance infinitesimalReductionIsLeftAdjoint : q.infinitesimalReduction.toFunctor.IsLeftAdjoint :=
  q.reductionShapeAdjunction.isLeftAdjoint

/-- The infinitesimal shape functor `U ⋙ I` is a left adjoint, of `V ⋙ I`. -/
instance infinitesimalShapeIsLeftAdjoint : q.infinitesimalShape.toFunctor.IsLeftAdjoint :=
  q.shapeFlatAdjunction.isLeftAdjoint

/-- The infinitesimal shape functor `U ⋙ I` is a right adjoint, of `U ⋙ L`. -/
instance infinitesimalShapeIsRightAdjoint : q.infinitesimalShape.toFunctor.IsRightAdjoint :=
  q.reductionShapeAdjunction.isRightAdjoint

/-- The infinitesimal flat functor `V ⋙ I` is a right adjoint, of `U ⋙ I`. -/
instance infinitesimalFlatIsRightAdjoint : q.infinitesimalFlat.toFunctor.IsRightAdjoint :=
  q.shapeFlatAdjunction.isRightAdjoint

/-- If `L` preserves finite products, so does the reduction functor `U ⋙ L`; the functor `U`
preserves limits as the right adjoint of `L`. -/
theorem infinitesimalReductionPreservesFiniteProducts [PreservesFiniteProducts L] :
    PreservesFiniteProducts q.infinitesimalReduction.toFunctor := by
  have : U.IsRightAdjoint := q.adj₁.isRightAdjoint
  change PreservesFiniteProducts (U ⋙ L)
  infer_instance

section FullyFaithful

variable [I.Full] [I.Faithful]

/-- If `I` is fully faithful, so is `L`: the equivalence `Adjunction.Triple.fullyFaithfulEquiv`
of the triple `L ⊣ U ⊣ I`, applied to the full faithfulness of `I`. -/
def infinitesimalLeftFullyFaithful : L.FullyFaithful :=
  q.leftTriple.fullyFaithfulEquiv.symm (Functor.FullyFaithful.ofFullyFaithful I)

/-- If `I` is fully faithful, the comultiplication `whiskerRight (whiskerLeft U q.adj₁.unit) L`
of reduction is an isomorphism. -/
instance infinitesimalReductionComultiplicationIsIso : IsIso q.infinitesimalReduction.δ := by
  have : L.Full := q.infinitesimalLeftFullyFaithful.full
  have : L.Faithful := q.infinitesimalLeftFullyFaithful.faithful
  change IsIso (whiskerRight (whiskerLeft U q.adj₁.unit) L)
  infer_instance

/-- If `I` is fully faithful, the multiplication `whiskerRight (whiskerLeft U q.adj₂.counit) I`
of infinitesimal shape is an isomorphism. -/
instance infinitesimalShapeMultiplicationIsIso : IsIso q.infinitesimalShape.μ := by
  change IsIso (whiskerRight (whiskerLeft U q.adj₂.counit) I)
  infer_instance

/-- If `I` is fully faithful, the comultiplication `whiskerRight (whiskerLeft V q.adj₃.unit) I`
of infinitesimal flat is an isomorphism. -/
instance infinitesimalFlatComultiplicationIsIso : IsIso q.infinitesimalFlat.δ := by
  change IsIso (whiskerRight (whiskerLeft V q.adj₃.unit) I)
  infer_instance

/-- If `I` is fully faithful, the left-exact modality
`LeftExactModality.ofIdempotentMonad q.infinitesimalShape`: functor `U ⋙ I`, unit `q.adj₂.unit`,
finite-limit preservation from the right adjoint `U ⋙ I`. -/
def infinitesimalModality : LeftExactModality C :=
  LeftExactModality.ofIdempotentMonad q.infinitesimalShape

/-- The functor of `q.infinitesimalModality` is `U ⋙ I`. -/
@[simp]
theorem infinitesimalModality_functor : q.infinitesimalModality.functor = U ⋙ I := rfl

/-- The unit of `q.infinitesimalModality` is `q.adj₂.unit`. -/
@[simp]
theorem infinitesimalModality_unit : q.infinitesimalModality.unit = q.adj₂.unit := rfl

/-- If `I` is fully faithful, `(U ⋙ L) ⋙ (U ⋙ I) ≅ U ⋙ I`: infinitesimal shape absorbs
reduction. The forward component at `X` is `I.map (U.map (q.adj₁.counit.app X))`, the inverse
component `I.map (q.adj₁.unit.app (U.obj X))`. -/
def infinitesimalShapeReductionAbsorptionIso : (U ⋙ L) ⋙ (U ⋙ I) ≅ U ⋙ I :=
  letI : L.Full := q.infinitesimalLeftFullyFaithful.full
  letI : L.Faithful := q.infinitesimalLeftFullyFaithful.faithful
  q.leftTriple.outerCoreflectionReflectionIso

/-- The forward component of `q.infinitesimalShapeReductionAbsorptionIso` at `X` is
`I.map (U.map (q.adj₁.counit.app X))`. -/
@[simp]
theorem infinitesimalShapeReductionAbsorptionIso_hom_app (X : C) :
    q.infinitesimalShapeReductionAbsorptionIso.hom.app X = I.map (U.map (q.adj₁.counit.app X)) := by
  have : L.Full := q.infinitesimalLeftFullyFaithful.full
  have : L.Faithful := q.infinitesimalLeftFullyFaithful.faithful
  exact q.leftTriple.outerCoreflectionReflectionIso_hom_app X

/-- The inverse component of `q.infinitesimalShapeReductionAbsorptionIso` at `X` is
`I.map (q.adj₁.unit.app (U.obj X))`. -/
@[simp]
theorem infinitesimalShapeReductionAbsorptionIso_inv_app (X : C) :
    q.infinitesimalShapeReductionAbsorptionIso.inv.app X = I.map (q.adj₁.unit.app (U.obj X)) := by
  rw [← cancel_mono (q.infinitesimalShapeReductionAbsorptionIso.hom.app X), Iso.inv_hom_id_app,
    infinitesimalShapeReductionAbsorptionIso_hom_app, ← I.map_comp,
    q.adj₁.right_triangle_components]
  exact (I.map_id _).symm

/-- If `I` is fully faithful, `(U ⋙ I) ⋙ (U ⋙ L) ≅ U ⋙ L`: reduction absorbs infinitesimal
shape. The forward component at `X` is `L.map (q.adj₂.counit.app (U.obj X))`, the inverse
component `L.map (U.map (q.adj₂.unit.app X))`. -/
def infinitesimalReductionShapeAbsorptionIso : (U ⋙ I) ⋙ (U ⋙ L) ≅ U ⋙ L :=
  q.leftTriple.outerReflectionCoreflectionIso

/-- The forward component of `q.infinitesimalReductionShapeAbsorptionIso` at `X` is
`L.map (q.adj₂.counit.app (U.obj X))`. -/
@[simp]
theorem infinitesimalReductionShapeAbsorptionIso_hom_app (X : C) :
    q.infinitesimalReductionShapeAbsorptionIso.hom.app X = L.map (q.adj₂.counit.app (U.obj X)) :=
  q.leftTriple.outerReflectionCoreflectionIso_hom_app X

/-- The inverse component of `q.infinitesimalReductionShapeAbsorptionIso` at `X` is
`L.map (U.map (q.adj₂.unit.app X))`. -/
@[simp]
theorem infinitesimalReductionShapeAbsorptionIso_inv_app (X : C) :
    q.infinitesimalReductionShapeAbsorptionIso.inv.app X = L.map (U.map (q.adj₂.unit.app X)) :=
  q.leftTriple.outerReflectionCoreflectionIso_inv_app X

/-- If `I` is fully faithful, `(V ⋙ I) ⋙ (U ⋙ I) ≅ V ⋙ I`: infinitesimal shape absorbs
infinitesimal flat. The forward component at `X` is `I.map (q.adj₂.counit.app (V.obj X))`, the
inverse component `q.adj₂.unit.app (I.obj (V.obj X))`. -/
def infinitesimalShapeFlatAbsorptionIso : (V ⋙ I) ⋙ (U ⋙ I) ≅ V ⋙ I :=
  q.rightTriple.coreflectionReflectionIso

/-- The forward component of `q.infinitesimalShapeFlatAbsorptionIso` at `X` is
`I.map (q.adj₂.counit.app (V.obj X))`. -/
@[simp]
theorem infinitesimalShapeFlatAbsorptionIso_hom_app (X : C) :
    q.infinitesimalShapeFlatAbsorptionIso.hom.app X = I.map (q.adj₂.counit.app (V.obj X)) :=
  q.rightTriple.coreflectionReflectionIso_hom_app X

/-- The inverse component of `q.infinitesimalShapeFlatAbsorptionIso` at `X` is
`q.adj₂.unit.app (I.obj (V.obj X))`. -/
@[simp]
theorem infinitesimalShapeFlatAbsorptionIso_inv_app (X : C) :
    q.infinitesimalShapeFlatAbsorptionIso.inv.app X = q.adj₂.unit.app (I.obj (V.obj X)) :=
  q.rightTriple.coreflectionReflectionIso_inv_app X

/-- If `I` is fully faithful, `(U ⋙ I) ⋙ (V ⋙ I) ≅ U ⋙ I`: infinitesimal flat absorbs
infinitesimal shape. The forward component at `X` is `q.adj₃.counit.app (I.obj (U.obj X))`, the
inverse component `I.map (q.adj₃.unit.app (U.obj X))`. -/
def infinitesimalFlatShapeAbsorptionIso : (U ⋙ I) ⋙ (V ⋙ I) ≅ U ⋙ I :=
  q.rightTriple.reflectionCoreflectionIso

/-- The forward component of `q.infinitesimalFlatShapeAbsorptionIso` at `X` is
`q.adj₃.counit.app (I.obj (U.obj X))`. -/
@[simp]
theorem infinitesimalFlatShapeAbsorptionIso_hom_app (X : C) :
    q.infinitesimalFlatShapeAbsorptionIso.hom.app X = q.adj₃.counit.app (I.obj (U.obj X)) :=
  q.rightTriple.reflectionCoreflectionIso_hom_app X

/-- The inverse component of `q.infinitesimalFlatShapeAbsorptionIso` at `X` is
`I.map (q.adj₃.unit.app (U.obj X))`. -/
@[simp]
theorem infinitesimalFlatShapeAbsorptionIso_inv_app (X : C) :
    q.infinitesimalFlatShapeAbsorptionIso.inv.app X = I.map (q.adj₃.unit.app (U.obj X)) := by
  rw [← cancel_mono (q.infinitesimalFlatShapeAbsorptionIso.hom.app X), Iso.inv_hom_id_app,
    infinitesimalFlatShapeAbsorptionIso_hom_app]
  exact (q.adj₃.left_triangle_components (U.obj X)).symm

/-- If `I` is fully faithful, the unit of `U ⊣ I` is invertible at `X` exactly when the counit of
`I ⊣ V` is: `IsIso (q.adj₂.unit.app X) ↔ IsIso (q.adj₃.counit.app X)`. -/
theorem infinitesimalShapeFixed_iff_infinitesimalFlatFixed (X : C) :
    IsIso (q.adj₂.unit.app X) ↔ IsIso (q.adj₃.counit.app X) :=
  q.rightTriple.isIso_adj₁_unit_app_iff_isIso_adj₂_counit_app X

end FullyFaithful

end CategoryTheory.Adjunction.Quadruple
