/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.Monoidal.Basic
public import MathlibExt.AlgebraicTopology.ModelCategory.BrownCofibrantFunctor

/-!
# A unit witness from a cofibrant approximant, without closedness

Let `d` be a supplied cofibration/trivial-fibration factorization of `⊥ ⟶ 𝟙_ C`, and let
`p : P ⟶ 𝟙_ C` be a weak map from a cofibrant object such that `p ▷ X` is weak for every cofibrant
`X`. Take a supplied lift `ℓ : P ⟶ d.Z` with `ℓ ≫ d.p = p`. If right tensoring by every cofibrant
object sends trivial cofibrations with cofibrant source to weak equivalences
(`WhiskerRightTrivialCofibrationWeak`), then `Q = d.Z` and `q = d.p` form a
`MonoidalUnitAxiomWitness`. The proof:

* `ℓ` is weak by two-out-of-three;
* `ℓ ▷ X` is weak by the covariant Brown lemma (`BrownCofibrantFunctor`) for `tensorRight X`;
* `(ℓ ▷ X) ≫ (q ▷ X) = p ▷ X` is weak, hence so is `q ▷ X`.

Only a model structure and a monoidal structure are used: no braiding, no closed structure, no
pushout-product axiom, and no cofibrancy of the tensor unit. A chosen lift is provided by
`approximantLift`, and `whiskerRight_lift_weak_of_copair` uses a supplied Brown copair
factorization of the lift.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe v u

open CategoryTheory Limits MonoidalCategory MorphismProperty

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C] [MonoidalCategory C]

variable (C) in
/-- **Right whiskering of trivial cofibrations by cofibrant objects.** The condition on a model
category `C` with a monoidal structure that right tensoring by each cofibrant object sends trivial
cofibrations with cofibrant source to weak equivalences. -/
def WhiskerRightTrivialCofibrationWeak : Prop :=
  ∀ X : C, IsCofibrant X → ∀ ⦃A B : C⦄ (j : A ⟶ B), IsCofibrant A →
    trivialCofibrations C j → weakEquivalences C (j ▷ X)

namespace UnitApproximant

variable (d : MapFactorizationData (cofibrations C) (trivialFibrations C) (initial.to (𝟙_ C)))

/-- Let `d` factor the map `⊥_ C ⟶ 𝟙_ C` from the initial object to the unit as a cofibration
`d.i : ⊥_ C ⟶ d.Z` followed by a trivial fibration `d.p : d.Z ⟶ 𝟙_ C`. For every morphism
`p : P ⟶ 𝟙_ C`, the square with top `⊥_ C ⟶ d.Z`, left `⊥_ C ⟶ P`, right `d.p` and bottom `p`
commutes. -/
theorem sq {P : C} (p : P ⟶ 𝟙_ C) : CommSq (initial.to d.Z) (initial.to P) d.p p :=
  ⟨initialIsInitial.hom_ext _ _⟩

/-- For a cofibrant object `P` and a morphism `p : P ⟶ 𝟙_ C`, a chosen lift in the square `sq d p`:
a morphism `ℓ : P ⟶ d.Z` with `ℓ ≫ d.p = p` whose composite with `⊥_ C ⟶ P` is `⊥_ C ⟶ d.Z`. -/
noncomputable def approximantLiftStruct {P : C} (p : P ⟶ 𝟙_ C) [IsCofibrant P] :
    (sq d p).LiftStruct := by
  have : Cofibration (initial.to P) := inferInstance
  have : Fibration d.p := ((mem_trivialFibrations_iff d.p).mp d.hp).1
  have : WeakEquivalence d.p := ((mem_trivialFibrations_iff d.p).mp d.hp).2
  have h : (sq d p).HasLift := inferInstance
  exact h.exists_lift.some

/-- For a cofibrant object `P` and a morphism `p : P ⟶ 𝟙_ C`, the morphism `P ⟶ d.Z` of the chosen
lift structure `approximantLiftStruct d p`, a lift of `p` through the trivial fibration
`d.p : d.Z ⟶ 𝟙_ C`. -/
noncomputable def approximantLift {P : C} (p : P ⟶ 𝟙_ C) [IsCofibrant P] : P ⟶ d.Z :=
  (approximantLiftStruct d p).l

@[reassoc]
theorem approximantLift_fac {P : C} (p : P ⟶ 𝟙_ C) [IsCofibrant P] :
    approximantLift d p ≫ d.p = p :=
  (approximantLiftStruct d p).fac_right

/-- Let `d.p : d.Z ⟶ 𝟙_ C` be the trivial fibration of a factorization `d` of `⊥_ C ⟶ 𝟙_ C` as a
cofibration followed by a trivial fibration. If `p : P ⟶ 𝟙_ C` is a weak equivalence and
`ℓ : P ⟶ d.Z` satisfies `ℓ ≫ d.p = p`, then `ℓ` is a weak equivalence. -/
theorem lift_weak {P : C} {p : P ⟶ 𝟙_ C} (hp : weakEquivalences C p) {ℓ : P ⟶ d.Z}
    (hℓ : ℓ ≫ d.p = p) : weakEquivalences C ℓ :=
  (weakEquivalences C).of_postcomp ℓ d.p d.hp.2 (hℓ ▸ hp)

/-- Let `d.p : Z ⟶ 𝟙_ C` be the trivial fibration of a factorization of `⊥_ C ⟶ 𝟙_ C` as a
cofibration followed by a trivial fibration. If `ℓ : P ⟶ Z` and `p : P ⟶ 𝟙_ C` satisfy
`ℓ ≫ d.p = p`, then `(ℓ ▷ X) ≫ (d.p ▷ X) = p ▷ X` for every object `X`. -/
theorem lift_whiskerRight_fac {P : C} {p : P ⟶ 𝟙_ C} {ℓ : P ⟶ d.Z} (hℓ : ℓ ≫ d.p = p) (X : C) :
    (ℓ ▷ X) ≫ (d.p ▷ X) = p ▷ X := by
  rw [← comp_whiskerRight, hℓ]

/-- Assume `WhiskerRightTrivialCofibrationWeak C`, and let `d.p : Z ⟶ 𝟙_ C` be the trivial fibration
of a factorization of `⊥_ C ⟶ 𝟙_ C` as a cofibration followed by a trivial fibration. Let `P` be
cofibrant, `p : P ⟶ 𝟙_ C` a weak equivalence, `ℓ : P ⟶ Z` with `ℓ ≫ d.p = p`, and `X` cofibrant, and
let `coprod.desc ℓ (𝟙 Z) : P ⨿ Z ⟶ Z` be factored as a cofibration followed by a trivial fibration.
Then `ℓ ▷ X` is a weak equivalence. -/
theorem whiskerRight_lift_weak_of_copair (hTC : WhiskerRightTrivialCofibrationWeak C)
    {P : C} [IsCofibrant P] {p : P ⟶ 𝟙_ C} (hp : weakEquivalences C p) {ℓ : P ⟶ d.Z}
    (hℓ : ℓ ≫ d.p = p) (X : C) (hX : IsCofibrant X)
    (b : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (coprod.desc ℓ (𝟙 d.Z))) :
    weakEquivalences C (ℓ ▷ X) := by
  have : IsCofibrant d.Z :=
    (isCofibrant_iff_of_isInitial d.i initialIsInitial).mpr ((cofibration_iff _).mpr d.hi)
  have : WeakEquivalence ℓ := (weakEquivalence_iff _).2 (lift_weak d hp hℓ)
  exact (weakEquivalence_iff _).1
    (functor_weakEquivalence_of_copairFactorization (tensorRight X) (hTC X hX) b)

/-- Assume `WhiskerRightTrivialCofibrationWeak C`, and let `d.p : Z ⟶ 𝟙_ C` be the trivial fibration
of a factorization of `⊥_ C ⟶ 𝟙_ C` as a cofibration followed by a trivial fibration. Let `P` be
cofibrant, `p : P ⟶ 𝟙_ C` a weak equivalence, `ℓ : P ⟶ Z` with `ℓ ≫ d.p = p`, and `X` cofibrant.
Then `ℓ ▷ X` is a weak equivalence. -/
theorem whiskerRight_lift_weak (hTC : WhiskerRightTrivialCofibrationWeak C)
    {P : C} [IsCofibrant P] {p : P ⟶ 𝟙_ C} (hp : weakEquivalences C p) {ℓ : P ⟶ d.Z}
    (hℓ : ℓ ≫ d.p = p) (X : C) (hX : IsCofibrant X) :
    weakEquivalences C (ℓ ▷ X) := by
  have : IsCofibrant d.Z :=
    (isCofibrant_iff_of_isInitial d.i initialIsInitial).mpr ((cofibration_iff _).mpr d.hi)
  have : WeakEquivalence ℓ := (weakEquivalence_iff _).2 (lift_weak d hp hℓ)
  exact (weakEquivalence_iff _).1
    (functor_weakEquivalence_of_trivialCofibrations (tensorRight X) (hTC X hX) ℓ)

/-- Assume `WhiskerRightTrivialCofibrationWeak C`, let `d.p : Z ⟶ 𝟙_ C` be the trivial fibration of
a factorization of `⊥_ C ⟶ 𝟙_ C` as a cofibration followed by a trivial fibration, and let `P` be
cofibrant with a weak equivalence `p : P ⟶ 𝟙_ C` such that `p ▷ X` is a weak equivalence for every
cofibrant `X`, and `ℓ : P ⟶ Z` with `ℓ ≫ d.p = p`. Then `d.p ▷ X` is a weak equivalence for every
cofibrant `X`. -/
theorem whiskerRight_q_weak (hTC : WhiskerRightTrivialCofibrationWeak C)
    {P : C} [IsCofibrant P] {p : P ⟶ 𝟙_ C} (hp : weakEquivalences C p)
    (hpX : ∀ X : C, IsCofibrant X → weakEquivalences C (p ▷ X)) {ℓ : P ⟶ d.Z}
    (hℓ : ℓ ≫ d.p = p) (X : C) (hX : IsCofibrant X) :
    weakEquivalences C (d.p ▷ X) :=
  (weakEquivalences C).of_precomp (ℓ ▷ X) (d.p ▷ X) (whiskerRight_lift_weak d hTC hp hℓ X hX)
    (lift_whiskerRight_fac d hℓ X ▸ hpX X hX)

/-- **The unit witness.** Assume `WhiskerRightTrivialCofibrationWeak C`. Let `d` factor
`⊥_ C ⟶ 𝟙_ C` as a cofibration into `d.Z` followed by a trivial fibration `d.p`, let `p : P ⟶ 𝟙_ C`
be a weak equivalence from a cofibrant `P` such that `p ▷ X` is weak for every cofibrant `X`, and
let `ℓ : P ⟶ d.Z` satisfy `ℓ ≫ d.p = p`. This is the `MonoidalUnitAxiomWitness` (a cofibrant `Q`
with a trivial fibration `q : Q ⟶ 𝟙_ C` such that `q ▷ X` is weak for every cofibrant `X`) with
`Q = d.Z` and `q = d.p`. -/
noncomputable def witness (hTC : WhiskerRightTrivialCofibrationWeak C)
    {P : C} [IsCofibrant P] (p : P ⟶ 𝟙_ C) (hp : weakEquivalences C p)
    (hpX : ∀ X : C, IsCofibrant X → weakEquivalences C (p ▷ X)) (ℓ : P ⟶ d.Z)
    (hℓ : ℓ ≫ d.p = p) : MonoidalUnitAxiomWitness C where
  Q := d.Z
  q := d.p
  Q_cofibrant :=
    (isCofibrant_iff_of_isInitial d.i initialIsInitial).mpr ((cofibration_iff _).mpr d.hi)
  q_trivialFibration := d.hp
  tensor_weak X hX := whiskerRight_q_weak d hTC hp hpX hℓ X hX

@[simp]
theorem witness_Q (hTC : WhiskerRightTrivialCofibrationWeak C)
    {P : C} [IsCofibrant P] (p : P ⟶ 𝟙_ C) (hp : weakEquivalences C p)
    (hpX : ∀ X : C, IsCofibrant X → weakEquivalences C (p ▷ X)) (ℓ : P ⟶ d.Z)
    (hℓ : ℓ ≫ d.p = p) : (witness d hTC p hp hpX ℓ hℓ).Q = d.Z := rfl

@[simp]
theorem witness_q (hTC : WhiskerRightTrivialCofibrationWeak C)
    {P : C} [IsCofibrant P] (p : P ⟶ 𝟙_ C) (hp : weakEquivalences C p)
    (hpX : ∀ X : C, IsCofibrant X → weakEquivalences C (p ▷ X)) (ℓ : P ⟶ d.Z)
    (hℓ : ℓ ≫ d.p = p) : (witness d hTC p hp hpX ℓ hℓ).q = d.p := rfl

end UnitApproximant

end HomotopicalAlgebra
