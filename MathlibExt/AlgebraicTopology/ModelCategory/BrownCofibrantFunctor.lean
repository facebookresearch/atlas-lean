/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# Brown's lemma for covariant functors on cofibrant objects

A functor `F : C ⥤ D` between model categories that sends trivial cofibrations with cofibrant
source to weak equivalences sends weak equivalences between cofibrant objects to weak
equivalences. No adjoint, colimit preservation, monoidal, braided or closed structure is used.

The factorization is supplied, so its legs can be read back:

* `mem_trivialCofibrations` gives trivial cofibrations for the factor `h.i` when `f` is weak
  and for the section `h.s`;
* `functor_weakEquivalence_of_cofibrantBrownFactorization` concludes from the two legs alone;
* `functor_weakEquivalence_of_copairFactorization` takes a supplied cofibration/trivial-fibration
  factorization of the actual copair `coprod.desc f (𝟙 Y)`, with the legs `coprod.inl ≫ d.i` and
  `coprod.inr ≫ d.i` of `CofibrantBrownFactorization.mk'`.

The existing `sourceFunctor_weak_of_trivialCofibrations` (`BrownSourceFunctor`) is the
contravariant form; `IsQuillenAdjunction.map_weakEquivalence_of_cofibrantBrownFactorization`
(`PushoutProductBrown`) requires a Quillen adjunction.

## References

* K. S. Brown, *Abstract homotopy theory and generalized sheaf cohomology* (1973), §I.1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uC vC uD vD

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]

variable {D : Type uD} [Category.{vD} D] [ModelCategory D]

/-- If `F` sends both legs `h.i` and `h.s` of a supplied cofibrant Brown factorization of `f` to
weak equivalences, then `F.map f` is a weak equivalence. -/
theorem functor_weakEquivalence_of_cofibrantBrownFactorization (F : C ⥤ D) {X Y : C}
    {f : X ⟶ Y} (h : CofibrantBrownFactorization f) [WeakEquivalence (F.map h.i)]
    [WeakEquivalence (F.map h.s)] : WeakEquivalence (F.map f) := by
  have hsp : F.map h.s ≫ F.map h.p = 𝟙 (F.obj Y) := by
    rw [← F.map_comp, h.s_p, F.map_id]
  have : WeakEquivalence (F.map h.p) := weakEquivalence_of_precomp_of_fac hsp
  rw [← h.fac, F.map_comp]
  infer_instance

/-- **Brown's lemma for a covariant functor, supplied factorization.** If `F` sends every trivial
cofibration with cofibrant source to a weak equivalence, then it sends the weak map `f` between
cofibrant objects to a weak equivalence, through the two trivial legs of `h`. -/
theorem functor_weakEquivalence_of_trivialCofibrations_of_brownFactorization (F : C ⥤ D)
    (hF : ∀ ⦃A B : C⦄ (j : A ⟶ B), IsCofibrant A → trivialCofibrations C j →
      weakEquivalences D (F.map j))
    {X Y : C} {f : X ⟶ Y} [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence f]
    (h : CofibrantBrownFactorization f) : WeakEquivalence (F.map f) := by
  have : WeakEquivalence (F.map h.i) :=
    (weakEquivalence_iff _).2 (hF h.i inferInstance (mem_trivialCofibrations h.i))
  have : WeakEquivalence (F.map h.s) :=
    (weakEquivalence_iff _).2 (hF h.s inferInstance (mem_trivialCofibrations h.s))
  exact functor_weakEquivalence_of_cofibrantBrownFactorization F h

/-- **Brown's lemma for a covariant functor with a supplied copair factorization.**
If `F` sends every trivial cofibration with cofibrant source to a weak equivalence, then
`F.map f` is a weak equivalence for every weak equivalence `f : X ⟶ Y` between cofibrant
objects. The supplied cofibration/trivial-fibration factorization `d` of
`coprod.desc f (𝟙 Y)` gives the legs `coprod.inl ≫ d.i` and `coprod.inr ≫ d.i`. -/
theorem functor_weakEquivalence_of_copairFactorization (F : C ⥤ D)
    (hF : ∀ ⦃A B : C⦄ (j : A ⟶ B), IsCofibrant A → trivialCofibrations C j →
      weakEquivalences D (F.map j))
    {X Y : C} {f : X ⟶ Y} [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence f]
    (d : MapFactorizationData (cofibrations C) (trivialFibrations C) (coprod.desc f (𝟙 Y))) :
    WeakEquivalence (F.map f) :=
  functor_weakEquivalence_of_trivialCofibrations_of_brownFactorization F hF
    (CofibrantBrownFactorization.mk' f d)

/-- **Brown's lemma for a covariant functor.** If `F` sends every trivial cofibration
with cofibrant source to a weak equivalence, then `F.map f` is a weak equivalence for each
weak equivalence `f` between cofibrant objects. This uses Mathlib's chosen factorization. -/
theorem functor_weakEquivalence_of_trivialCofibrations (F : C ⥤ D)
    (hF : ∀ ⦃A B : C⦄ (j : A ⟶ B), IsCofibrant A → trivialCofibrations C j →
      weakEquivalences D (F.map j))
    {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence f] :
    WeakEquivalence (F.map f) :=
  functor_weakEquivalence_of_copairFactorization F hF
    (MorphismProperty.factorizationData _ _ _)

end HomotopicalAlgebra
