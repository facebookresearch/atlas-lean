/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monad.Monadicity

/-!
# Categories presented by monad algebras

A presentation of `U : D ⥤ C` specifies a monad `T`, an equivalence `D ≌ T.Algebra`, and a natural
isomorphism from its composite with `T.forget` to `U`. It supplies the free left adjoint,
faithfulness, conservativity, and creation of coequalizers of pairs whose images under `U` have a
split coequalizer. Beck's comparison-functor formulation is used when the two categories have the
same morphism universe, as required by that Mathlib theorem. The forgetful functor of any monad
has a presentation with identity equivalence and identity carrier isomorphism.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category Limits

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- A presentation of `U : D ⥤ C` specifies a monad `T : Monad C`, an equivalence
`e : D ≌ T.Algebra`, and a natural isomorphism `e.functor ⋙ T.forget ≅ U`. Unlike monadicity
alone, this datum retains that particular monad and equivalence. The equivalence includes its
inverse, unit, counit, and triangle identities. -/
structure EilenbergMoorePresentation (U : D ⥤ C) where
  /-- The monad on the carrier category. -/
  monad : Monad C
  /-- The specified equivalence with the category of algebras. -/
  equivalence : D ≌ monad.Algebra
  /-- The forward equivalence commutes with the carrier functor. -/
  forgetIso : equivalence.functor ⋙ monad.forget ≅ U

namespace EilenbergMoorePresentation

variable {U : D ⥤ C}

/-- The free functor is `T.free ⋙ e.inverse`, sending `X` to the inverse image of the free algebra
`(T X, μ_X)` and `f` to the inverse image of `T(f)`. -/
def free (P : EilenbergMoorePresentation U) : C ⥤ D :=
  P.monad.free ⋙ P.equivalence.inverse

/-- The free functor is left adjoint to the carrier functor, by composing the inverse equivalence
adjunction with `T.free ⊣ T.forget` along the specified carrier isomorphism. -/
def adjunction (P : EilenbergMoorePresentation U) : P.free ⊣ U :=
  (P.monad.adj.comp P.equivalence.symm.toAdjunction).ofNatIsoRight P.forgetIso

/-- The carrier functor of a presentation is a right adjoint. -/
theorem isRightAdjoint (P : EilenbergMoorePresentation U) : U.IsRightAdjoint :=
  P.adjunction.isRightAdjoint

/-- The carrier functor of a presentation is faithful. -/
theorem faithful (P : EilenbergMoorePresentation U) : U.Faithful := by
  let : P.equivalence.functor.IsEquivalence := P.equivalence.isEquivalence_functor
  exact Functor.Faithful.of_iso P.forgetIso

/-- The carrier functor of a presentation reflects isomorphisms. -/
theorem reflectsIsomorphisms (P : EilenbergMoorePresentation U) : U.ReflectsIsomorphisms := by
  let : P.equivalence.functor.IsEquivalence := P.equivalence.isEquivalence_functor
  exact reflectsIsomorphisms_of_iso P.forgetIso

/-- The forgetful functor of a monad `T` is presented by `T`, with the identity equivalence of
`T.Algebra` and the identity carrier isomorphism. -/
def ofMonad (T : Monad C) : EilenbergMoorePresentation T.forget where
  monad := T
  equivalence := Equivalence.refl
  forgetIso := Iso.refl _

end EilenbergMoorePresentation

namespace Functor

/-- If `α : F ≅ G` and the images of `f,g` under `G` have a split coequalizer `π`, then their
images under `F` have one. Its projection is `α.hom.app Y ≫ π`, its right section is
`s ≫ α.inv.app Y`, and its left section is `α.hom.app Y ≫ t ≫ α.inv.app X`. -/
theorem isSplitPair_of_iso {F G : D ⥤ C} (α : F ≅ G)
    {X Y : D} (f g : X ⟶ Y) [G.IsSplitPair f g] : F.IsSplitPair f g := by
  let π := HasSplitCoequalizer.coequalizerπ (G.map f) (G.map g)
  let q := HasSplitCoequalizer.isSplitCoequalizer (G.map f) (G.map g)
  refine ⟨⟨_, α.hom.app Y ≫ π, ⟨?_⟩⟩⟩
  refine
    { rightSection := q.rightSection ≫ α.inv.app Y
      leftSection := α.hom.app Y ≫ q.leftSection ≫ α.inv.app X
      condition := ?_
      rightSection_π := ?_
      leftSection_bottom := ?_
      leftSection_top := ?_ }
  · dsimp only [π]
    rw [α.hom.naturality_assoc, α.hom.naturality_assoc, q.condition]
  · simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    exact q.rightSection_π
  · simp only [Category.assoc]
    rw [← α.inv.naturality g, q.leftSection_bottom_assoc, Iso.hom_inv_id_app]
  · dsimp only [π]
    simp only [Category.assoc]
    rw [← α.inv.naturality f, q.leftSection_top_assoc]

end Functor

namespace EilenbergMoorePresentation

variable {U : D ⥤ C}

/-- For independently sized categories and a presentation `P` of `U`, `U` creates a coequalizer of
any `f,g` whose images under `U` have a split coequalizer. -/
@[implicit_reducible]
def createsSplitCoequalizer (P : EilenbergMoorePresentation U)
    {X Y : D} (f g : X ⟶ Y) [U.IsSplitPair f g] :
    CreatesColimit (parallelPair f g) U := by
  letI : P.equivalence.functor.IsEquivalence := P.equivalence.isEquivalence_functor
  letI : (P.equivalence.functor ⋙ P.monad.forget).IsSplitPair f g :=
    Functor.isSplitPair_of_iso P.forgetIso f g
  letI : P.monad.forget.IsSplitPair
      (P.equivalence.functor.map f) (P.equivalence.functor.map g) := by
    change (P.equivalence.functor ⋙ P.monad.forget).IsSplitPair f g
    infer_instance
  letI : CreatesColimit
      (parallelPair (P.equivalence.functor.map f) (P.equivalence.functor.map g))
      P.monad.forget :=
    Monad.createsGSplitCoequalizersOfMonadic (G := P.monad.forget) _ _
  letI : CreatesColimit
      (parallelPair
        ((parallelPair f g ⋙ P.equivalence.functor).map WalkingParallelPairHom.left)
        ((parallelPair f g ⋙ P.equivalence.functor).map WalkingParallelPairHom.right))
      P.monad.forget := by
    simpa using (inferInstance : CreatesColimit
      (parallelPair (P.equivalence.functor.map f) (P.equivalence.functor.map g))
      P.monad.forget)
  letI : CreatesColimit (parallelPair f g ⋙ P.equivalence.functor) P.monad.forget :=
    createsColimitOfIsoDiagram P.monad.forget
      (diagramIsoParallelPair (parallelPair f g ⋙ P.equivalence.functor)).symm
  letI : CreatesColimit (parallelPair f g) (P.equivalence.functor ⋙ P.monad.forget) :=
    compCreatesColimit P.equivalence.functor P.monad.forget
  exact createsColimitOfNatIso P.forgetIso

/-- A monadic right adjoint has the presentation given by Mathlib's comparison equivalence
`Monad.comparison` and its carrier isomorphism `Monad.comparisonForget`. -/
def ofMonadicRightAdjoint (U : D ⥤ C) [MonadicRightAdjoint U] :
    EilenbergMoorePresentation U where
  monad := (monadicAdjunction U).toMonad
  equivalence := (Monad.comparison (monadicAdjunction U)).asEquivalence
  forgetIso := Monad.comparisonForget (monadicAdjunction U)

section Beck

variable {C' : Type u₁} [Category.{v₁} C']
variable {D' : Type u₂} [Category.{v₁} D']
variable {U' : D' ⥤ C'}

/-- When both categories have morphism universe `v₁`, a presentation supplies Mathlib's class
asserting creation of the coequalizer of every pair whose images have a split coequalizer. -/
@[implicit_reducible]
def createsSplitCoequalizers (P : EilenbergMoorePresentation U') :
    Monad.CreatesColimitOfIsSplitPair U' where
  out := P.createsSplitCoequalizer

/-- With a common morphism universe, the carrier functor of a presentation is monadic in
Mathlib's comparison-functor sense, by Beck's creation theorem. -/
@[implicit_reducible]
def monadicRightAdjoint (P : EilenbergMoorePresentation U') : MonadicRightAdjoint U' := by
  letI := P.createsSplitCoequalizers
  exact Monad.monadicOfCreatesGSplitCoequalizers P.adjunction

/-- For categories with a common morphism universe, a right adjoint creating coequalizers of the
pairs whose images have a split coequalizer has an explicit presentation by algebras. -/
def ofCreatesSplitCoequalizers {L : C' ⥤ D'} (adj : L ⊣ U')
    [Monad.CreatesColimitOfIsSplitPair U'] : EilenbergMoorePresentation U' := by
  letI : MonadicRightAdjoint U' := Monad.monadicOfCreatesGSplitCoequalizers adj
  exact ofMonadicRightAdjoint U'

end Beck

end EilenbergMoorePresentation

end CategoryTheory
