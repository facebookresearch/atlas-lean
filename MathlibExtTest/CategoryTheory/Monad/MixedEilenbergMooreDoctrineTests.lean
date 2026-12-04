/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.MixedEilenbergMooreDoctrine
import Mathlib.CategoryTheory.Types.Basic

/-!
# Mixed distributive laws as comonads in the bicategory of monads

The generic tests evaluate forgetting the monad on objects, 1-morphisms and 2-morphisms of
comonads in the bicategory of monads in an arbitrary bicategory, with identity constraints, and
the carrier pseudofunctor. For `Cat`, they check that evaluation gives the law, base changes and
compatible transformations of the reconstructed ordinary data, and the monadic and comonadic parts
of an indexed family.

The concrete tests reconstruct the writer–environment law as a comonad in `MonadBicat Cat` and
transport the colored compatible pair through the doctrine along the oplax transformation of the
base change doubling the writer effect, and evaluate the comonad comparison of the base change
flipping the environment after forgetting the monad.
-/

open CategoryTheory

noncomputable section

namespace MixedEilenbergMooreDoctrineTests

open Bicategory.LaxTrans (MonadBicat)
open Bicategory.OplaxTrans (ComonadBicat)
open scoped Bicategory.LaxTrans.MonadBicat Lax.LaxTrans
open scoped Bicategory.OplaxTrans.ComonadBicat Oplax.OplaxTrans
open MixedEMDoctrine

section Generic

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

example (X : ComonadBicat (MonadBicat B)) :
    ((toCoEM B).obj X).obj = (monadOf B X).obj ⟨⟨PUnit.unit⟩⟩ := rfl

example (X : ComonadBicat (MonadBicat B)) :
    ((toCoEM B).obj X).hom = (homOf B X).app ⟨⟨PUnit.unit⟩⟩ := rfl

example {X Y : ComonadBicat (MonadBicat B)} (M : X ⟶ Y) :
    ((toCoEM B).map M).app ⟨⟨PUnit.unit⟩⟩ = (M.app ⟨⟨PUnit.unit⟩⟩).app ⟨⟨PUnit.unit⟩⟩ := rfl

example {X Y : ComonadBicat (MonadBicat B)} {M N : X ⟶ Y} (Γ : M ⟶ N) :
    ((toCoEM B).map₂ Γ).as.app ⟨⟨PUnit.unit⟩⟩ =
      (Γ.as.app ⟨⟨PUnit.unit⟩⟩).as.app ⟨⟨PUnit.unit⟩⟩ := rfl

-- Forgetting the monad has identity unitors and compositors.
example (X : ComonadBicat (MonadBicat B)) :
    ((toCoEM B).mapId X).hom = 𝟙 ((toCoEM B).map (𝟙 X)) := rfl

example {X Y Z : ComonadBicat (MonadBicat B)} (M : X ⟶ Y) (N : Y ⟶ Z) :
    ((toCoEM B).mapComp M N).inv = 𝟙 ((toCoEM B).map (M ≫ N)) := rfl

-- The carrier of a comonad in the bicategory of monads is the object of its monad.
example (X : ComonadBicat (MonadBicat B)) :
    (carrier B).obj X = (monadOf B X).obj ⟨⟨PUnit.unit⟩⟩ := rfl

example {X Y : ComonadBicat (MonadBicat B)} (M : X ⟶ Y) :
    (carrier B).map M = (M.app ⟨⟨PUnit.unit⟩⟩).app ⟨⟨PUnit.unit⟩⟩ := rfl

end Generic

section Cat

universe w v u

-- Evaluation in `Cat`: the law is the naturality of `homOf`, and the comonad is that of
-- `comonadOf`.
example (X : ComonadBicat (MonadBicat Cat.{v, u})) (A : MonadBicat.carrier (monadOf Cat X)) :
    (law X).app A =
      (Monad.EMDoctrine.OneCell.baseChange (homOf Cat X)).comparison.app A := rfl

example (X : ComonadBicat (MonadBicat Cat.{v, u})) :
    (comonad X).ε = (comonadOf Cat X).comonad.ε := rfl

example (X : ComonadBicat (MonadBicat Cat.{v, u})) :
    (comonad X).δ = (comonadOf Cat X).comonad.δ := rfl

example {X Y : ComonadBicat (MonadBicat Cat.{v, u})} (M : X ⟶ Y)
    (A : MonadBicat.carrier (monadOf Cat X)) :
    (OneCell.baseChange M).monadBaseChange.comparison.app A =
      (Monad.EMDoctrine.OneCell.baseChange (M.app ⟨⟨PUnit.unit⟩⟩)).comparison.app A := rfl

example {X Y : ComonadBicat (MonadBicat Cat.{v, u})} (M : X ⟶ Y)
    (A : MonadBicat.carrier (monadOf Cat X)) :
    (OneCell.baseChange M).comonadBaseChange.comparison.app A =
      (Comonad.CoEMDoctrine.OneCell.baseChange ((toCoEM Cat).map M)).comparison.app A := rfl

example {X Y : ComonadBicat (MonadBicat Cat.{v, u})} {M N : X ⟶ Y} (Γ : M ⟶ N) :
    (TwoCell.baseChange Γ).carrier = Monad.EMDoctrine.TwoCell.carrier (Γ.as.app ⟨⟨PUnit.unit⟩⟩) :=
  rfl

-- Reconstruction from ordinary data and evaluation are inverse on laws, comparisons and
-- carriers.
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable {T : Monad C} {G : Comonad C} {S : Monad D} {H : Comonad D}

example (Λ : MixedDistributiveLaw T G) : law (ofLaw Λ) = Λ := law_ofLaw Λ

example (Λ : MixedDistributiveLaw T G) : MonadBicat.monad (monadOf Cat (ofLaw Λ)) = T := rfl

example (Λ : MixedDistributiveLaw T G) : comonad (ofLaw Λ) = G := rfl

example {Λ : MixedDistributiveLaw T G} {Λ' : MixedDistributiveLaw S H} {F : C ⥤ D}
    (M : Λ.BaseChange Λ' F) (A : C) :
    (OneCell.baseChange (OneCell.ofBaseChange M)).monadBaseChange.comparison.app A =
      M.monadBaseChange.comparison.app A := rfl

example {Λ : MixedDistributiveLaw T G} {Λ' : MixedDistributiveLaw S H} {F : C ⥤ D}
    (M : Λ.BaseChange Λ' F) (A : C) :
    (OneCell.baseChange (OneCell.ofBaseChange M)).comonadBaseChange.comparison.app A =
      M.comonadBaseChange.comparison.app A := rfl

example {Λ : MixedDistributiveLaw T G} {Λ' : MixedDistributiveLaw S H} {F Q : C ⥤ D}
    {M : Λ.BaseChange Λ' F} {N : Λ.BaseChange Λ' Q}
    (α : MixedDistributiveLaw.BaseChange.TwoCell M N) (A : C) :
    (TwoCell.baseChange (TwoCell.ofBaseChange α)).carrier.app A = α.carrier.app A := rfl

-- The monadic and comonadic parts of an indexed family of mixed distributive laws.
variable {B : Type u} [Bicategory.{w, v} B]

example (E : IndexedMixedFamily.{w, v, u, v, u} B) :
    E.toIndexedMonadFamily.toPseudofunctor =
      E.toPseudofunctor.comp (ComonadBicat.forget (MonadBicat Cat.{v, u})) := rfl

example (E : IndexedMixedFamily.{w, v, u, v, u} B) :
    E.toIndexedComonadFamily.toPseudofunctor = E.toPseudofunctor.comp (toCoEM Cat.{v, u}) := rfl

example (E : IndexedMixedFamily.{w, v, u, v, u} B) (b : B) :
    (E.algebraSemantics.obj b : Type _) =
      (MonadBicat.monad ((ComonadBicat.forget (MonadBicat Cat.{v, u})).obj
        (E.toPseudofunctor.obj b))).Algebra := rfl

example (E : IndexedMixedFamily.{w, v, u, v, u} B) (b : B) :
    (E.coalgebraSemantics.obj b : Type _) =
      ((toCoEM Cat).obj (E.toPseudofunctor.obj b)).comonad.Coalgebra := rfl

example (E : IndexedMixedFamily.{w, v, u, v, u} B) {b b' : B} (f : b ⟶ b') :
    IsIso (OneCell.baseChange (E.toPseudofunctor.map f)).comonadBaseChange.comparison :=
  E.comonadComparison_isIso f

end Cat

section WriterEnvironment

private def writerFunctor : Type ⥤ Type where
  obj X := ℕ × X
  map f := ↾fun p => (p.1, f p.2)

private def writerMonad : Monad Type where
  toFunctor := writerFunctor
  η :=
    { app X := ↾fun x => (0, x)
      naturality _ _ f := by ext x; rfl }
  μ :=
    { app X := ↾fun p => (p.1 + p.2.1, p.2.2)
      naturality _ _ f := by ext x; rfl }
  assoc X := by
    ext p
    rcases p with ⟨n, m, k, x⟩
    change (n + (m + k), x) = ((n + m) + k, x)
    rw [Nat.add_assoc]
  left_unit X := by
    ext p
    rcases p with ⟨n, x⟩
    change (0 + n, x) = (n, x)
    rw [Nat.zero_add]
  right_unit X := by
    ext p
    rcases p with ⟨n, x⟩
    change (n + 0, x) = (n, x)
    rw [Nat.add_zero]

private def environmentFunctor : Type ⥤ Type where
  obj X := Bool × X
  map f := ↾fun p => (p.1, f p.2)

private def environmentComonad : Comonad Type where
  toFunctor := environmentFunctor
  ε :=
    { app X := ↾fun p => p.2
      naturality _ _ f := by ext x; rfl }
  δ :=
    { app X := ↾fun p => (p.1, p)
      naturality _ _ f := by ext x; rfl }
  coassoc X := by ext p; rfl
  left_counit X := by ext p; rfl
  right_counit X := by ext p; rfl

private def law : MixedDistributiveLaw writerMonad environmentComonad where
  app X := ↾fun p => (p.2.1, p.1, p.2.2)
  naturality _ _ f := by ext p; rfl
  app_η X := by ext p; rfl
  app_μ X := by ext p; rfl
  app_ε X := by ext p; rfl
  app_δ X := by ext p; rfl

-- The natural numbers colored by `Bool`, with the addition action and the color coaction.
private def coloredAlgebra : writerMonad.Algebra where
  A := ℕ × Bool
  a := ↾fun p => (p.1 + p.2.1, p.2.2)
  unit := by
    apply ConcreteCategory.hom_ext
    intro p
    rcases p with ⟨n, b⟩
    change (0 + n, b) = (n, b)
    rw [Nat.zero_add]
  assoc := by
    apply ConcreteCategory.hom_ext
    intro p
    rcases p with ⟨n, m, k, b⟩
    change ((n + m) + k, b) = (n + (m + k), b)
    rw [Nat.add_assoc]

private def coloredCoalgebra : environmentComonad.Coalgebra where
  A := ℕ × Bool
  a := ↾fun p => (p.2, p)
  counit := by ext p; rfl
  coassoc := by ext p; rfl

private def coloredBialgebra : law.liftComonadToAlgebra.Coalgebra where
  A := coloredAlgebra
  a :=
    { f := coloredCoalgebra.a
      h := by ext p; rfl }
  counit := by
    apply Monad.Algebra.Hom.ext
    ext p
    rfl
  coassoc := by
    apply Monad.Algebra.Hom.ext
    ext p
    rfl

-- Doubling the writer effect is a non-invertible monad endomorphism, compatible with the law and
-- the identity comonad comparison.
private def doubleEffect : Monad.EMBaseChange writerMonad writerMonad (𝟭 Type) where
  comparison :=
    { app X := ↾fun p => (2 * p.1, p.2)
      naturality _ _ f := by ext p; rfl }
  unit_app X := by ext p; rfl
  multiplication_app X := by
    ext p
    rcases p with ⟨n, m, x⟩
    change (2 * (n + m), x) = (2 * n + 2 * m, x)
    rw [Nat.mul_add]

private def doubleBaseChange : law.BaseChange law (𝟭 Type) where
  monadBaseChange := doubleEffect
  comonadBaseChange := Comonad.CoEMBaseChange.id environmentComonad
  law_app X := by ext p; rfl

-- Flipping the environment is a comonad comparison compatible with the law.
private def flipEnvironment :
    Comonad.CoEMBaseChange environmentComonad environmentComonad (𝟭 Type) where
  comparison :=
    { app X := ↾fun p => (!p.1, p.2)
      naturality _ _ f := by ext p; rfl }
  counit_app X := by ext p; rfl
  comultiplication_app X := by ext p; rfl

private def flipBaseChange : law.BaseChange law (𝟭 Type) where
  monadBaseChange := Monad.EMBaseChange.id writerMonad
  comonadBaseChange := flipEnvironment
  law_app X := by ext p; rfl

private abbrev mixedObject : ComonadBicat (MonadBicat Cat.{0, 1}) := ofLaw law

-- These identity functors only change the stated category, so that concrete compatible pairs can
-- be evaluated as functions of types.
private def toLaw : (MixedEMDoctrine.law mixedObject).liftComonadToAlgebra.Coalgebra ⥤
    law.liftComonadToAlgebra.Coalgebra := 𝟭 _

private def fromLaw : law.liftComonadToAlgebra.Coalgebra ⥤
    (MixedEMDoctrine.law mixedObject).liftComonadToAlgebra.Coalgebra := 𝟭 _

private def doubling : mixedObject ⟶ mixedObject := OneCell.ofBaseChange doubleBaseChange

private def flipping : mixedObject ⟶ mixedObject := OneCell.ofBaseChange flipBaseChange

-- The writer monad and the environment comonad are recovered, and the law is the original one.
example : MonadBicat.monad (monadOf Cat mixedObject) = writerMonad := rfl

example : comonad mixedObject = environmentComonad := rfl

example : MixedEMDoctrine.law mixedObject = law := rfl

example : ((toCoEM Cat).obj mixedObject).comonad = environmentComonad := rfl

example : ((carrier Cat).obj mixedObject : Type 1) = Type := rfl

-- Transport through the doctrine along the doubling doubles the effect added by the action.
example : (toLaw.obj ((OneCell.baseChange doubling).bialgebraLift.obj
    (fromLaw.obj coloredBialgebra))).A.a (3, 5, true) = (11, true) := rfl

example : (toLaw.obj ((OneCell.baseChange doubling).bialgebraLift.obj
    (fromLaw.obj coloredBialgebra))).a.f (5, true) = (true, 5, true) := rfl

-- Transport through the doctrine along the flip reads the opposite color.
example : (toLaw.obj ((OneCell.baseChange flipping).bialgebraLift.obj
    (fromLaw.obj coloredBialgebra))).a.f (5, true) = (false, 5, true) := rfl

-- After forgetting the monad, the flip is the comonad comparison of the environment comonad.
example (X : Type) : (Comonad.CoEMDoctrine.OneCell.baseChange
    ((toCoEM Cat).map flipping)).comparison.app X = flipEnvironment.comparison.app X := rfl

-- The doubling evaluates to the doubling monad comparison on the monad part.
example (X : Type) : (Monad.EMDoctrine.OneCell.baseChange
    ((ComonadBicat.forget (MonadBicat Cat.{0, 1})).map doubling)).comparison.app X =
      doubleEffect.comparison.app X := rfl

-- The identity compatible transformation of the doubling as a modification.
example : (TwoCell.baseChange (TwoCell.ofBaseChange
    (MixedDistributiveLaw.BaseChange.TwoCell.id doubleBaseChange))).carrier = 𝟙 (𝟭 Type) := rfl

end WriterEnvironment

end MixedEilenbergMooreDoctrineTests
