/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Adjunction.InfinitesimalEtale
public import MathlibExtTest.CategoryTheory.Adjunction.InfinitesimalModalitiesTests
public import MathlibExtTest.CategoryTheory.NatTrans.CartesianMorphismsTest
public import Mathlib.CategoryTheory.Limits.Lattice

/-!
# Tests for formally étale morphisms of an adjoint quadruple

The abstract examples keep independent universes. For the Galois quadruple on the chains `Fin 4`
and `Fin 3` with infinitesimal shape `![0, 2, 2, 3]`, the formally étale morphisms of `Fin 4` are
the identities, the morphisms out of `0` and `2 ≤ 3`; the morphisms `1 ≤ 2` and `1 ≤ 3` are not.
In `Fin 3`, with `L = ![0, 1, 3]` and `I = ![0, 2, 3]`, the morphism `1 ≤ 2` is not formally
étale, matching `L.map (1 ≤ 2) = (1 ≤ 3)`, while `0 ≤ 2` is. The factorization of `1 ≤ 3` passes
through `2`. These are ordinary category diagnostics, with no topos or geometric model.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty

namespace MathlibExtTest.InfinitesimalEtale

section IndependentUniverses

universe vC vR uC uR

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Category.{vR} R]
  {L I : R ⥤ C} {U V : C ⥤ R} (q : Adjunction.Quadruple L U I V)

example {X Y : C} (f : X ⟶ Y) :
    q.formallyEtale f ↔
      IsPullback f (q.adj₂.unit.app X) (q.adj₂.unit.app Y) ((U ⋙ I).map f) :=
  Iff.rfl

-- Corollary 3.10.24: isomorphisms, composition, left cancellation, retracts, base change.
example : q.formallyEtale.IsMultiplicative ∧ q.formallyEtale.RespectsIso ∧
    q.formallyEtale.HasOfPostcompProperty q.formallyEtale ∧
      q.formallyEtale.IsStableUnderRetracts ∧ q.formallyEtale.IsStableUnderBaseChange :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    q.formallyEtale_isStableUnderBaseChange⟩

example {X Y : C} (f : X ⟶ Y) [IsIso f] : q.formallyEtale f :=
  q.formallyEtale.of_isIso f

-- Proposition 3.10.23: the weak factorization system, with unique lifts.
example [I.Full] [I.Faithful] [HasPullbacks C] :
    IsWeakFactorizationSystem ((isomorphisms C).inverseImage (U ⋙ I)) q.formallyEtale :=
  q.isWeakFactorizationSystem_formallyEtale

example {A B X Y : C} {e : A ⟶ B} {m : X ⟶ Y} {u : A ⟶ X} {v : B ⟶ Y}
    [IsIso ((U ⋙ I).map e)] (hm : q.formallyEtale m) (sq : CommSq u e m v) (l : B ⟶ X)
    (h₁ : e ≫ l = u) (h₂ : l ≫ m = v) : l = NatTrans.liftOfCartesian q.adj₂.unit hm sq :=
  NatTrans.eq_liftOfCartesian q.adj₂.unit hm sq l h₁ h₂

section Reduced

variable [L.Full] [L.Faithful]

example {X Y : R} (f : X ⟶ Y) :
    q.reducedFormallyEtale f ↔
      IsPullback (L.map f) (q.leftTriple.leftToRight.app X) (q.leftTriple.leftToRight.app Y)
        (I.map f) :=
  Iff.rfl

-- The transformation `φ` has components `η_{L X} ≫ inv (I.map (unit X))`.
example (X : R) : q.leftTriple.leftToRight.app X =
    q.adj₂.unit.app (L.obj X) ≫ inv (I.map (q.adj₁.unit.app X)) :=
  q.leftTriple.leftToRight_app

-- Remark 3.10.20.
example {X Y : R} (f : X ⟶ Y) : q.reducedFormallyEtale f ↔ q.formallyEtale (L.map f) :=
  q.reducedFormallyEtale_iff f

-- Proposition 3.10.25: isomorphisms, composition, left cancellation, retracts, and base change
-- along pullbacks preserved by `L`.
example : q.reducedFormallyEtale.IsMultiplicative ∧ q.reducedFormallyEtale.RespectsIso ∧
    q.reducedFormallyEtale.HasOfPostcompProperty q.reducedFormallyEtale ∧
      q.reducedFormallyEtale.IsStableUnderRetracts :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

example {X Y Y' S : R} {f : X ⟶ S} {g : Y ⟶ S} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
    (sq : IsPullback f' g' g f) [PreservesLimit (cospan g f) L]
    (hg : q.reducedFormallyEtale g) : q.reducedFormallyEtale g' :=
  q.reducedFormallyEtale_of_isPullback sq hg

end Reduced

end IndependentUniverses

namespace Chains

open MathlibExtTest.InfinitesimalModalities.Chains MathlibExtTest.CartesianMorphisms

/-- A morphism `x ⟶ y` of `Fin 4` is formally étale exactly when every common lower bound of `y`
and of the infinitesimal shape `(restriction ⋙ right).obj x` of `x` lies below `x`. -/
theorem formallyEtale_iff {x y : Fin 4} (f : x ⟶ y) :
    quadruple.formallyEtale f ↔
      ∀ T : Fin 4, T ≤ y → T ≤ (restriction ⋙ right).obj x → T ≤ x :=
  ⟨fun h _ hy hx ↦ le_of_isPullback h hy hx, fun h ↦ isPullback_of_forall_le _ _ _ _ h⟩

example : quadruple.formallyEtale (homOfLE (by decide : (0 : Fin 4) ≤ 1)) :=
  (formallyEtale_iff _).2 (by decide)

example : quadruple.formallyEtale (homOfLE (by decide : (2 : Fin 4) ≤ 3)) :=
  (formallyEtale_iff _).2 (by decide)

theorem not_formallyEtale_one_two :
    ¬ quadruple.formallyEtale (homOfLE (by decide : (1 : Fin 4) ≤ 2)) := by
  rw [formallyEtale_iff]
  decide

theorem not_formallyEtale_one_three :
    ¬ quadruple.formallyEtale (homOfLE (by decide : (1 : Fin 4) ≤ 3)) := by
  rw [formallyEtale_iff]
  decide

-- Base change of the formally étale `0 ≤ 3` along `2 ≤ 3` is `0 ≤ 2`.
example : quadruple.formallyEtale (homOfLE (by decide : (0 : Fin 4) ≤ 2)) :=
  quadruple.formallyEtale.of_isPullback
    (isPullback_of_forall_le (homOfLE (by decide : (0 : Fin 4) ≤ 0))
      (homOfLE (by decide : (0 : Fin 4) ≤ 2)) (homOfLE (by decide : (0 : Fin 4) ≤ 3))
      (homOfLE (by decide : (2 : Fin 4) ≤ 3)) (by decide))
    ((formallyEtale_iff _).2 (by decide))

instance : left.Full :=
  (quadruple.leftTriple.fullyFaithfulEquiv.symm (Functor.FullyFaithful.ofFullyFaithful right)).full
instance : left.Faithful :=
  (quadruple.leftTriple.fullyFaithfulEquiv.symm
    (Functor.FullyFaithful.ofFullyFaithful right)).faithful

/-- A morphism `x ⟶ y` of `Fin 3` is reduced formally étale exactly when every common lower bound
of `L y` and `I x` lies below `L x`. -/
theorem reducedFormallyEtale_iff' {x y : Fin 3} (f : x ⟶ y) :
    quadruple.reducedFormallyEtale f ↔
      ∀ T : Fin 4, T ≤ left.obj y → T ≤ right.obj x → T ≤ left.obj x :=
  ⟨fun h _ hy hx ↦ le_of_isPullback h hy hx, fun h ↦ isPullback_of_forall_le _ _ _ _ h⟩

theorem reducedFormallyEtale_zero_two :
    quadruple.reducedFormallyEtale (homOfLE (by decide : (0 : Fin 3) ≤ 2)) :=
  (reducedFormallyEtale_iff' _).2 (by decide)

theorem not_reducedFormallyEtale_one_two :
    ¬ quadruple.reducedFormallyEtale (homOfLE (by decide : (1 : Fin 3) ≤ 2)) := by
  rw [reducedFormallyEtale_iff']
  decide

-- Remark 3.10.20 on the chains: `L.map (1 ≤ 2) = (1 ≤ 3)` is not formally étale.
example : ¬ quadruple.formallyEtale (left.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) :=
  fun h ↦ not_reducedFormallyEtale_one_two ((quadruple.reducedFormallyEtale_iff _).2 h)

example : quadruple.formallyEtale (left.map (homOfLE (by decide : (0 : Fin 3) ≤ 2))) :=
  (quadruple.reducedFormallyEtale_iff _).1 reducedFormallyEtale_zero_two

-- Base change in `Fin 3` along `1 ≤ 2`, a pullback that `L` preserves as a right adjoint.
example : quadruple.reducedFormallyEtale (homOfLE (by decide : (0 : Fin 3) ≤ 1)) :=
  quadruple.reducedFormallyEtale_of_isPullback
    (isPullback_of_forall_le (homOfLE (by decide : (0 : Fin 3) ≤ 0))
      (homOfLE (by decide : (0 : Fin 3) ≤ 1)) (homOfLE (by decide : (0 : Fin 3) ≤ 2))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)) (by decide))
    reducedFormallyEtale_zero_two

-- The factorization system on `Fin 4`: `1 ≤ 3` factors as `1 ≤ 2` (inverted by `U ⋙ I`) followed
-- by `2 ≤ 3` (formally étale); `1 ≤ 2` does not lift against itself.
example : IsWeakFactorizationSystem ((isomorphisms (Fin 4)).inverseImage (restriction ⋙ right))
    quadruple.formallyEtale :=
  inferInstance

example : (isomorphisms (Fin 4)).inverseImage (restriction ⋙ right)
    (homOfLE (by decide : (1 : Fin 4) ≤ 2)) :=
  isIso_of_le _ (by decide)

example : HasLiftingProperty (homOfLE (by decide : (1 : Fin 4) ≤ 2))
    (homOfLE (by decide : (2 : Fin 4) ≤ 3)) :=
  have : IsIso ((restriction ⋙ right).map (homOfLE (by decide : (1 : Fin 4) ≤ 2))) :=
    isIso_of_le _ (by decide)
  NatTrans.hasLiftingProperty_of_cartesianMorphisms quadruple.adj₂.unit
    ((formallyEtale_iff _).2 (by decide))

example : ¬ HasLiftingProperty (homOfLE (by decide : (1 : Fin 4) ≤ 2))
    (homOfLE (by decide : (1 : Fin 4) ≤ 2)) := by
  intro h
  have sq : CommSq (𝟙 (1 : Fin 4)) (homOfLE (by decide : (1 : Fin 4) ≤ 2))
    (homOfLE (by decide : (1 : Fin 4) ≤ 2)) (𝟙 2) := ⟨Subsingleton.elim _ _⟩
  exact absurd (leOfHom sq.lift) (by decide)

end Chains

end MathlibExtTest.InfinitesimalEtale
