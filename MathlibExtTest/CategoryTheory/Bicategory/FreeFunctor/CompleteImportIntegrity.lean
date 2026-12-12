/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Bicategory.FreeFunctor.Basic
import MathlibExt.CategoryTheory.Bicategory.FreeFunctor.Options
import MathlibExt.CategoryTheory.Bicategory.FreeFunctor.Tactic
import MathlibExtTest.CategoryTheory.Bicategory.FreeFunctor.TacticTests

noncomputable section
namespace MathlibExtTest.Bicategory.FreeFunctor.CompleteImportIntegrity
open CategoryTheory CategoryTheory.Bicategory CategoryTheory.FreeFunctorBicategory
open scoped Bicategory
universe uS uO uF vG uT vT wT u v w
variable {S : Type uS} {Ob : S → Type uO} [∀ s, Quiver.{vG} (Ob s)]
  {Fun : S → S → Type uF} {s t : S}

example (a b : FObj Ob Fun s) : (a ⟶ b) ≌ Discrete (NPath a b) :=
  normalizeEquiv a b
example (a b : FObj Ob Fun s) (f : a ⟶ b) :
    (normalizeUnitIso a b).app f = (λ_ f).symm ≪≫ normalizeIso f NPath.nil := by
  apply Iso.ext
  rfl
example {a b : FObj Ob Fun s} (q : NPath a b) :
    normalizeAux (inclusionPath q) NPath.nil = q :=
  normalizeAux_inclusionPath q

-- Native generators and formal images remain distinct constructors.
example (a : Ob s) (f : a ⟶ a) :
    (Hom.of (Fun := Fun) f : FObj.of a ⟶ FObj.of a) ≠ 𝟙 (FObj.of a) := by
  intro h
  cases h
example (F : Fun s t) (a : FObj Ob Fun s) (b : Ob t) :
    FObj.map F a ≠ FObj.of b := by
  intro h
  cases h

section Interpretation
variable {X : S → Type uT} [∀ s, Bicategory.{wT, vT} (X s)]
  (Φ : ∀ s, Prefunctor (Ob s) (X s)) (FF : ∀ s t, Fun s t → (X s ⥤ᵖ X t))

example (s : S) : FObj Ob Fun s ⥤ᵖ X s := lift Φ FF s
example (F : Fun s t) {a b c : FObj Ob Fun s} (f : a ⟶ b) (g : b ⟶ c) :
    (lift Φ FF t).map₂ (mapCompIso F f g).inv =
      ((FF s t F).mapComp (liftHom Φ FF f) (liftHom Φ FF g)).inv :=
  rfl
example (F : Fun s t) (a : FObj Ob Fun s) :
    (lift Φ FF t).map₂ (mapIdIso F a).hom =
      ((FF s t F).mapId (liftObj Φ FF a)).hom :=
  rfl
example {a b : FObj Ob Fun s} {f g : a ⟶ b} (η θ : f ⟶ g) :
    (lift Φ FF s).map₂ η = (lift Φ FF s).map₂ θ :=
  congrArg (fun z : f ⟶ g => (lift Φ FF s).map₂ z) (Subsingleton.elim η θ)
end Interpretation

section TacticBoundary
variable {C : Type u} [Bicategory.{w, v} C] {a b : C} {f : a ⟶ b}

-- A refusal of this true equation describes the current reifier boundary.
example (η : f ⟶ f) : η = η := by
  fail_if_success functor_coherence
  rfl
example : True := by
  fail_if_success functor_coherence
  trivial
end TacticBoundary

end MathlibExtTest.Bicategory.FreeFunctor.CompleteImportIntegrity

#print axioms CategoryTheory.FreeFunctorBicategory.normalize_naturality
#print axioms CategoryTheory.FreeFunctorBicategory.normalizeEquiv
#print axioms CategoryTheory.FreeFunctorBicategory.lift
