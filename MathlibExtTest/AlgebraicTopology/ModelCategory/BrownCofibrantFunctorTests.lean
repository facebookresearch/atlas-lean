/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.BrownCofibrantFunctor
public import Mathlib.CategoryTheory.Monoidal.Category

/-! # Semantic tests for Brown's lemma on covariant functors -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

section Copair

variable {X Y : C} [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y)
  (d : MapFactorizationData (cofibrations C) (trivialFibrations C) (coprod.desc f (𝟙 Y)))

/-- The legs of the copair factorization are the literal composites with the coproduct
injections, and the projection is the factorization's own trivial fibration. -/
example : (CofibrantBrownFactorization.mk' f d).i = coprod.inl ≫ d.i ∧
    (CofibrantBrownFactorization.mk' f d).s = coprod.inr ≫ d.i ∧
    (CofibrantBrownFactorization.mk' f d).p = d.p :=
  ⟨rfl, rfl, rfl⟩

/-- The two leg equations, read from the copair factorization `d.fac`. -/
example : (coprod.inl ≫ d.i) ≫ d.p = f ∧ (coprod.inr ≫ d.i) ≫ d.p = 𝟙 Y := by
  constructor <;> rw [Category.assoc, d.fac] <;> simp

/-- Both legs are trivial cofibrations. -/
example [WeakEquivalence f] :
    trivialCofibrations C (coprod.inl ≫ d.i) ∧ trivialCofibrations C (coprod.inr ≫ d.i) :=
  ⟨(CofibrantBrownFactorization.mk' f d).trivialCofibrations_i,
    (CofibrantBrownFactorization.mk' f d).trivialCofibrations_s⟩

/-- The identity functor: its premise holds since trivial cofibrations are weak. -/
example [WeakEquivalence f] :
    WeakEquivalence ((𝟭 C).map f) :=
  functor_weakEquivalence_of_copairFactorization (𝟭 C) (fun _ _ _ _ hj => hj.2) d

end Copair

section Tensor

variable [MonoidalCategory C]

/-- The receiving shape: right tensoring by `K`, given that it sends trivial cofibrations with
cofibrant source to weak equivalences, preserves weak maps between cofibrant objects. No
braiding or closed structure is assumed. -/
example (K : C)
    (hK : ∀ ⦃A B : C⦄ (j : A ⟶ B), IsCofibrant A → trivialCofibrations C j →
      weakEquivalences C (j ▷ K))
    {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence f]
    (d : MapFactorizationData (cofibrations C) (trivialFibrations C) (coprod.desc f (𝟙 Y))) :
    weakEquivalences C (f ▷ K) :=
  (weakEquivalence_iff _).1
    (functor_weakEquivalence_of_copairFactorization (tensorRight K) hK d)

/-- The same through the chosen factorization. -/
example (K : C)
    (hK : ∀ ⦃A B : C⦄ (j : A ⟶ B), IsCofibrant A → trivialCofibrations C j →
      weakEquivalences C (j ▷ K))
    {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence f] :
    weakEquivalences C (f ▷ K) :=
  (weakEquivalence_iff _).1
    (functor_weakEquivalence_of_trivialCofibrations (tensorRight K) hK f)

end Tensor

#print axioms HomotopicalAlgebra.functor_weakEquivalence_of_cofibrantBrownFactorization
#print axioms HomotopicalAlgebra.functor_weakEquivalence_of_trivialCofibrations_of_brownFactorization
#print axioms HomotopicalAlgebra.functor_weakEquivalence_of_copairFactorization
#print axioms HomotopicalAlgebra.functor_weakEquivalence_of_trivialCofibrations
