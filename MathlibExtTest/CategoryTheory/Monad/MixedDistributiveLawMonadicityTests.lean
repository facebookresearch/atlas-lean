/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.MixedDistributiveLawBaseChange
import Mathlib.CategoryTheory.Types.Basic

/-!
# Presentations by algebras, mixed-law monadicity and base change of mixed laws

The generic tests use arbitrary categories. Presentations are checked on the free functor, the
adjunction, the transfer of split pairs along isomorphisms and on Mathlib's comparison
presentation of a monadic functor. For a mixed distributive law, the projections of compatible
pairs are checked to be presented and copresented by the lifted monad and comonad, with their
free and cofree objects, and to create the coequalizer and equalizer of Beck's canonical split
pairs.

The concrete tests use the non-idempotent writer monad `ℕ × -` and environment comonad `Bool × -`,
with the coordinate-swap mixed law `(n, (e, x)) ↦ (e, (n, x))`; the writer multiplication is not
injective and the environment comultiplication is not surjective. The free compatible pair on the
colored coalgebra and the cofree compatible pair on the colored algebra are evaluated, and so are
the transports of compatible pairs along the non-invertible base change that doubles the writer
effect, along its composite with itself, and along the base change that flips the environment.
-/

open CategoryTheory

noncomputable section

namespace MixedDistributiveLawMonadicityTests

section Presentation

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {U : D ⥤ C}

example (P : EilenbergMoorePresentation U) : P.free = P.monad.free ⋙ P.equivalence.inverse :=
  rfl

example (P : EilenbergMoorePresentation U) : P.free ⊣ U := P.adjunction

example (P : EilenbergMoorePresentation U) : U.IsRightAdjoint := P.isRightAdjoint

example (P : EilenbergMoorePresentation U) : U.Faithful := P.faithful

example (P : EilenbergMoorePresentation U) : U.ReflectsIsomorphisms := P.reflectsIsomorphisms

example (T : Monad C) : (EilenbergMoorePresentation.ofMonad T).monad = T := rfl

example (T : Monad C) (A : T.Algebra) :
    (EilenbergMoorePresentation.ofMonad T).forgetIso.hom.app A = 𝟙 A.A := rfl

example {F G : D ⥤ C} (α : F ≅ G) {X Y : D} (f g : X ⟶ Y) [G.IsSplitPair f g] :
    F.IsSplitPair f g :=
  Functor.isSplitPair_of_iso α f g

example (P : EilenbergMoorePresentation U) {X Y : D} (f g : X ⟶ Y) [U.IsSplitPair f g] :
    CreatesColimit (Limits.parallelPair f g) U :=
  P.createsSplitCoequalizer f g

end Presentation

section CommonUniverse

universe v u

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D] {U : D ⥤ C}

example (P : EilenbergMoorePresentation U) : MonadicRightAdjoint U := P.monadicRightAdjoint

example (P : EilenbergMoorePresentation U) : Monad.CreatesColimitOfIsSplitPair U :=
  P.createsSplitCoequalizers

example {L : C ⥤ D} (adj : L ⊣ U) [Monad.CreatesColimitOfIsSplitPair U] :
    EilenbergMoorePresentation U :=
  EilenbergMoorePresentation.ofCreatesSplitCoequalizers adj

-- The comparison presentation of a monadic functor retains the monad of its adjunction.
example [MonadicRightAdjoint U] :
    (EilenbergMoorePresentation.ofMonadicRightAdjoint U).monad =
      (monadicAdjunction U).toMonad := rfl

example [MonadicRightAdjoint U] (X : D) :
    (EilenbergMoorePresentation.ofMonadicRightAdjoint U).forgetIso.hom.app X =
      (Monad.comparisonForget (monadicAdjunction U)).hom.app X := rfl

end CommonUniverse

section Mixed

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C} {G : Comonad C}
  (Λ : MixedDistributiveLaw T G)

-- The projection keeping the coalgebra is presented by the lifted monad.
example : Λ.bialgebraPresentation.monad = Λ.liftMonadToCoalgebra := rfl

example : Λ.bialgebraPresentation.equivalence = Λ.coalgebraEquivAlgebra := rfl

example (A : Λ.liftComonadToAlgebra.Coalgebra) :
    Λ.bialgebraPresentation.forgetIso.hom.app A = 𝟙 (Λ.bialgebraToCoalgebra.obj A) := rfl

example : Λ.bialgebraToCoalgebra ⋙ G.forget = Λ.liftComonadToAlgebra.forget ⋙ T.forget :=
  Λ.bialgebraToCoalgebra_comp_forget

example (A : Λ.liftComonadToAlgebra.Coalgebra) :
    (Λ.bialgebraToCoalgebra.obj A).a = A.a.f := Λ.bialgebraToCoalgebra_obj_a A

example (A : Λ.liftComonadToAlgebra.Coalgebra) :
    (Λ.bialgebraToCoalgebra.obj A).A = A.A.A := Λ.bialgebraToCoalgebra_obj_A A

example {A B : Λ.liftComonadToAlgebra.Coalgebra} (f : A ⟶ B) :
    (Λ.bialgebraToCoalgebra.map f).f = f.f.f := Λ.bialgebraToCoalgebra_map_f f

example (A : G.Coalgebra) : (Λ.freeBialgebra.obj A).A.A = T.obj A.A :=
  Λ.freeBialgebra_obj_A_A A

example (A : G.Coalgebra) : (Λ.freeBialgebra.obj A).A.a = T.μ.app A.A :=
  Λ.freeBialgebra_obj_A_a A

example (A : G.Coalgebra) : (Λ.freeBialgebra.obj A).a.f = T.map A.a ≫ Λ.app A.A :=
  Λ.freeBialgebra_obj_a_f A

example {A B : G.Coalgebra} (f : A ⟶ B) : (Λ.freeBialgebra.map f).f.f = T.map f.f :=
  Λ.freeBialgebra_map_f_f f

example : Λ.freeBialgebra ⊣ Λ.bialgebraToCoalgebra := Λ.freeBialgebraAdjunction

example : MonadicRightAdjoint Λ.bialgebraToCoalgebra := inferInstance

example : Λ.bialgebraToCoalgebra.ReflectsIsomorphisms := inferInstance

-- Beck's canonical pair of an algebra of the adjunction's monad is split after keeping the
-- coalgebra, and its coequalizer is created.
example (A : Λ.freeBialgebraAdjunction.toMonad.Algebra) :
    CreatesColimit (Limits.parallelPair (Λ.freeBialgebra.map A.a)
      (Λ.freeBialgebraAdjunction.counit.app (Λ.freeBialgebra.obj A.A)))
      Λ.bialgebraToCoalgebra :=
  Λ.bialgebraPresentation.createsSplitCoequalizer _ _

-- The projection keeping the algebra is copresented by the lifted comonad.
example : Λ.cobialgebraCopresentation.comonad = Λ.liftComonadToAlgebra := rfl

example (A : T.Algebra) : (Λ.cofreeCobialgebra.obj A).A.a = G.δ.app A.A :=
  Λ.cofreeCobialgebra_obj_A_a A

example (A : T.Algebra) : (Λ.cofreeCobialgebra.obj A).a.f = Λ.app A.A ≫ G.map A.a :=
  Λ.cofreeCobialgebra_obj_a_f A

example {A B : T.Algebra} (f : A ⟶ B) : (Λ.cofreeCobialgebra.map f).f.f = G.map f.f :=
  Λ.cofreeCobialgebra_map_f_f f

example (A : Λ.liftMonadToCoalgebra.Algebra) :
    (Λ.cobialgebraToAlgebra.obj A).a = A.a.f := Λ.cobialgebraToAlgebra_obj_a A

example (A : Λ.liftMonadToCoalgebra.Algebra) :
    (Λ.cobialgebraToAlgebra.obj A).A = A.A.A := Λ.cobialgebraToAlgebra_obj_A A

example {A B : Λ.liftMonadToCoalgebra.Algebra} (f : A ⟶ B) :
    (Λ.cobialgebraToAlgebra.map f).f = f.f.f := Λ.cobialgebraToAlgebra_map_f f

example (A : T.Algebra) : (Λ.cofreeCobialgebra.obj A).A.A = G.obj A.A :=
  Λ.cofreeCobialgebra_obj_A_A A

example : Λ.cobialgebraToAlgebra ⊣ Λ.cofreeCobialgebra := Λ.cofreeCobialgebraAdjunction

example : ComonadicLeftAdjoint Λ.cobialgebraToAlgebra := inferInstance

example : Λ.cobialgebraToAlgebra.Faithful := inferInstance

example (A : Λ.cofreeCobialgebraAdjunction.toComonad.Coalgebra) :
    CreatesLimit (Limits.parallelPair (Λ.cofreeCobialgebra.map A.a)
      (Λ.cofreeCobialgebraAdjunction.unit.app (Λ.cofreeCobialgebra.obj A.A)))
      Λ.cobialgebraToAlgebra :=
  Λ.cobialgebraCopresentation.createsCosplitEqualizer _ _

-- A mixed distributive law is a monad comparison along `G` and a comonad comparison along `T`.
example (X : C) : Λ.toEMBaseChange.comparison.app X = Λ.app X := rfl

example (X : C) : Λ.toCoEMBaseChange.comparison.app X = Λ.app X := rfl

variable {D : Type u} [Category.{v} D] {S : Monad D} {H : Comonad D}
  {Λ' : MixedDistributiveLaw S H} {F : C ⥤ D}

example (X : C) : (MixedDistributiveLaw.BaseChange.id Λ).monadBaseChange.comparison.app X =
    𝟙 (T.obj X) := rfl

example (M : Λ.BaseChange Λ' F) (A : Λ.liftComonadToAlgebra.Coalgebra) :
    (M.bialgebraLift.obj A).A.a = M.monadBaseChange.comparison.app A.A.A ≫ F.map A.A.a :=
  M.bialgebraLift_obj_A_a A

example (M : Λ.BaseChange Λ' F) (A : Λ.liftComonadToAlgebra.Coalgebra) :
    (M.bialgebraLift.obj A).a.f = F.map A.a.f ≫ M.comonadBaseChange.comparison.app A.A.A :=
  M.bialgebraLift_obj_a_f A

example (M : Λ.BaseChange Λ' F) {A B : Λ.liftComonadToAlgebra.Coalgebra} (f : A ⟶ B) :
    (M.bialgebraLift.map f).f.f = F.map f.f.f :=
  M.bialgebraLift_map_f_f f

example (M : Λ.BaseChange Λ' F) :
    M.bialgebraLift ⋙ Λ'.coalgebraToAlgebra = Λ.coalgebraToAlgebra ⋙ M.cobialgebraLift :=
  M.bialgebraLift_comp_coalgebraToAlgebra

example (M : Λ.BaseChange Λ' F) :
    M.cobialgebraLift ⋙ Λ'.algebraToCoalgebra = Λ.algebraToCoalgebra ⋙ M.bialgebraLift :=
  M.cobialgebraLift_comp_algebraToCoalgebra

example (M : Λ.BaseChange Λ' F) :
    M.bialgebraLift ⋙ Λ'.bialgebraToCoalgebra =
      Λ.bialgebraToCoalgebra ⋙ M.comonadBaseChange.lift :=
  M.bialgebraLift_comp_bialgebraToCoalgebra

example (M : Λ.BaseChange Λ' F) :
    M.bialgebraLift ⋙ Λ'.liftComonadToAlgebra.forget =
      Λ.liftComonadToAlgebra.forget ⋙ M.monadBaseChange.lift :=
  M.bialgebraLift_comp_forget

example (M : Λ.BaseChange Λ' F) (A : T.Algebra) :
    (M.algebraCoBaseChange.comparison.app A).f = M.comonadBaseChange.comparison.app A.A := rfl

example (M : Λ.BaseChange Λ' F) (A : G.Coalgebra) :
    (M.coalgebraMonadBaseChange.comparison.app A).f = M.monadBaseChange.comparison.app A.A :=
  rfl

example {F₁ F₂ F₃ : C ⥤ D} {M : Λ.BaseChange Λ' F₁} {N : Λ.BaseChange Λ' F₂}
    {P : Λ.BaseChange Λ' F₃} (α : MixedDistributiveLaw.BaseChange.TwoCell M N)
    (β : MixedDistributiveLaw.BaseChange.TwoCell N P) (A : C) :
    (α.comp β).carrier.app A = α.carrier.app A ≫ β.carrier.app A := rfl

example {F₁ F₂ : C ⥤ D} {M : Λ.BaseChange Λ' F₁} {N : Λ.BaseChange Λ' F₂}
    (α : MixedDistributiveLaw.BaseChange.TwoCell M N) (A : Λ.liftComonadToAlgebra.Coalgebra) :
    (α.bialgebraLift.app A).f.f = α.carrier.app A.A.A :=
  MixedDistributiveLaw.BaseChange.TwoCell.bialgebraLift_app_f_f α A

example {F₁ F₂ : C ⥤ D} {M : Λ.BaseChange Λ' F₁} {N : Λ.BaseChange Λ' F₂}
    {α β : MixedDistributiveLaw.BaseChange.TwoCell M N} (h : α.carrier = β.carrier) : α = β :=
  MixedDistributiveLaw.BaseChange.TwoCell.ext h

example (M : Λ.BaseChange Λ' F) (A : Λ.liftComonadToAlgebra.Coalgebra) :
    ((MixedDistributiveLaw.BaseChange.TwoCell.id M).bialgebraLift.app A).f.f =
      𝟙 (F.obj A.A.A) := rfl

end Mixed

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

-- The writer multiplication is not injective, so the writer monad is not idempotent.
example : ¬ Function.Injective (writerMonad.μ.app PUnit) := by
  intro h
  have h' := h (a₁ := (1, 0, PUnit.unit)) (a₂ := (0, 1, PUnit.unit)) rfl
  exact Nat.one_ne_zero (congrArg Prod.fst h')

-- The environment comultiplication misses unequal successive environments, so the environment
-- comonad is not idempotent.
example : ¬ Function.Surjective (environmentComonad.δ.app PUnit) := by
  intro h
  obtain ⟨⟨e, x⟩, hx⟩ := h (true, false, PUnit.unit)
  have he₁ : e = true := congrArg Prod.fst hx
  have he₂ : e = false := congrArg (fun p => p.2.1) hx
  have : true = false := he₁.symm.trans he₂
  cases this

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

-- Keeping the coalgebra of the colored compatible pair gives the color coaction.
example : (law.bialgebraToCoalgebra.obj coloredBialgebra).a (5, true) = (true, 5, true) := rfl

-- The free compatible pair on the colored coalgebra adds writer effects and reads the color.
example : (law.freeBialgebra.obj coloredCoalgebra).A.a (2, 3, 5, true) = (5, 5, true) := rfl

example : (law.freeBialgebra.obj coloredCoalgebra).a.f (3, 5, true) = (true, 3, 5, true) := rfl

-- The cofree compatible pair on the colored algebra duplicates environments and adds effects
-- inside them.
example : (law.cofreeCobialgebra.obj coloredAlgebra).A.a (true, 5, false) =
    (true, true, 5, false) := rfl

example : (law.cofreeCobialgebra.obj coloredAlgebra).a.f (3, true, 5, false) =
    (true, 8, false) := rfl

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

example : ¬ Function.Surjective (doubleEffect.comparison.app PUnit) := by
  intro h
  obtain ⟨⟨n, u⟩, hn⟩ := h (1, PUnit.unit)
  have h' : 2 * n = 1 := congrArg Prod.fst hn
  omega

-- Transport doubles the effect added by the action and keeps the coaction.
example : (doubleBaseChange.bialgebraLift.obj coloredBialgebra).A.a (3, 5, true) = (11, true) :=
  rfl

example : (doubleBaseChange.bialgebraLift.obj coloredBialgebra).a.f (5, true) =
    (true, 5, true) := rfl

example : ((doubleBaseChange.comp doubleBaseChange).bialgebraLift.obj coloredBialgebra).A.a
    (3, 5, true) = (17, true) := rfl

-- The other presentation transports the same compatible pair.
example : ((doubleBaseChange.cobialgebraLift.obj
    (law.coalgebraToAlgebra.obj coloredBialgebra)).a.f) (3, 5, true) = (11, true) := rfl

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

-- Transport along the flip reads the opposite color and keeps the action.
example : (flipBaseChange.bialgebraLift.obj coloredBialgebra).a.f (5, true) =
    (false, 5, true) := rfl

example : (flipBaseChange.bialgebraLift.obj coloredBialgebra).A.a (3, 5, true) = (8, true) := rfl

-- Lifting the flip to the lifted comonad on algebras gives algebra morphisms flipping the color.
example : (flipBaseChange.algebraCoBaseChange.comparison.app coloredAlgebra).f (true, 5, false) =
    (false, 5, false) := rfl

-- Lifting the doubling to the lifted monad on coalgebras gives coalgebra morphisms doubling the
-- effect.
example : (doubleBaseChange.coalgebraMonadBaseChange.comparison.app coloredCoalgebra).f
    (3, 5, true) = (6, 5, true) := rfl

-- Beck's canonical pair of the colored compatible pair, for the free-compatible-pair adjunction,
-- has its coequalizer created by keeping the coalgebra.
example : CreatesColimit (Limits.parallelPair
    (law.freeBialgebra.map
      ((Monad.comparison law.freeBialgebraAdjunction).obj coloredBialgebra).a)
    (law.freeBialgebraAdjunction.counit.app (law.freeBialgebra.obj
      ((Monad.comparison law.freeBialgebraAdjunction).obj coloredBialgebra).A)))
    law.bialgebraToCoalgebra :=
  law.bialgebraPresentation.createsSplitCoequalizer _ _

end WriterEnvironment

end MixedDistributiveLawMonadicityTests
