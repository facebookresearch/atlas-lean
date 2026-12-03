/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Enriched.BivariantHomChange
public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenEnrichedHomLocalization

/-!
# Invertible full Hom changes from original weak maps

At the actual cofibrant source and fibrant target endpoints, the original
Brown proofs make both full Hom changes weak in V. The original localization
then makes the entire bivariant transformation invertible. No Hom Iso is
assumed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory MonoidalCategory Opposite

namespace HomotopicalAlgebra.ProjectedEnrichedHomChange

open CategoryTheory.Enriched.BivariantHomChange
open ChosenEnrichedHomLocalization

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  {F F' G G' : C ⥤ C} (σ : F' ⟶ F) (τ : G ⟶ G')

/-- The full bivariant change is invertible after the original weak localization. -/
theorem change_isIso (h : HomClassCompatibility (V := V) (C := C))
    (hF : ∀ X, IsCofibrant (F.obj X)) (hF' : ∀ X, IsCofibrant (F'.obj X))
    (hG : ∀ Y, IsFibrant (G.obj Y)) (hG' : ∀ Y, IsFibrant (G'.obj Y))
    (hσ : ∀ X, weakEquivalences C (σ.app X))
    (hτ : ∀ Y, weakEquivalences C (τ.app Y)) :
    IsIso (change σ τ (weakEquivalences V).Q) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro X
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro Y
  let : IsCofibrant (F.obj X.unop) := hF X.unop
  let : IsCofibrant (F'.obj X.unop) := hF' X.unop
  let : IsFibrant (G.obj Y) := hG Y
  let : IsFibrant (G'.obj Y) := hG' Y
  let : WeakEquivalence (σ.app X.unop) := (weakEquivalence_iff _).mpr (hσ X.unop)
  let : WeakEquivalence (τ.app Y) := (weakEquivalence_iff _).mpr (hτ Y)
  change IsIso ((weakEquivalences V).Q.map (component σ τ X.unop Y))
  exact Localization.inverts (weakEquivalences V).Q (weakEquivalences V) _
    ((weakEquivalences V).comp_mem _ _
      (hom_source_weak h (σ.app X.unop) (G.obj Y))
      (hom_target_weak h (F'.obj X.unop) (τ.app Y)))

/-- The necessary comparison Iso is constructed from the earned full-Hom weak inversion. -/
def iso (h : HomClassCompatibility (V := V) (C := C))
    (hF : ∀ X, IsCofibrant (F.obj X)) (hF' : ∀ X, IsCofibrant (F'.obj X))
    (hG : ∀ Y, IsFibrant (G.obj Y)) (hG' : ∀ Y, IsFibrant (G'.obj Y))
    (hσ : ∀ X, weakEquivalences C (σ.app X))
    (hτ : ∀ Y, weakEquivalences C (τ.app Y)) :
    functor (weakEquivalences V).Q F G ≅ functor (weakEquivalences V).Q F' G' := by
  let : IsIso (change σ τ (weakEquivalences V).Q) :=
    change_isIso σ τ h hF hF' hG hG' hσ hτ
  exact asIso (change σ τ (weakEquivalences V).Q)

end HomotopicalAlgebra.ProjectedEnrichedHomChange
