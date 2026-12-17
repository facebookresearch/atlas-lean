/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Adjunction.ComonadComparison
import MathlibExt.CategoryTheory.Adjunction.TripleComonad
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Limits.Types.Equalizers

/-!
# Clients of comonad comparisons and adjoint-triple comonads

The comparison clients keep four categories with independent object and morphism universes and
use both the square and its inverse. The counit and comultiplication laws are exactly what is
needed to lift Eilenberg–Moore coalgebras along `H`. The adjoint-triple clients use only the two
adjunctions of the triple, and the comonadicity client derives reflection of isomorphisms from
faithfulness and balancedness.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory Limits

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ v u

namespace MathlibExtTest.CategoryTheory.Adjunction.ComonadComparisonTests

section Comparison

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
variable {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
variable (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) {G : A ⥤ C} {H : B ⥤ D}

-- The component uses the inverse of the square and the right mate of its forward map.
example (α : G ⋙ L₂ ≅ L₁ ⋙ H) (X : B) :
    (Adjunction.comonadComparison adj₁ adj₂ α).app X =
      α.inv.app (R₁.obj X) ≫ L₂.map ((mateEquiv adj₁ adj₂ α.hom).app X) :=
  Adjunction.comonadComparison_app adj₁ adj₂ α X

example (α : G ⋙ L₂ ≅ L₁ ⋙ H) {X Y : B} (f : X ⟶ Y) :
    H.map ((adj₁.toComonad : B ⥤ B).map f) ≫ (Adjunction.comonadComparison adj₁ adj₂ α).app Y =
      (Adjunction.comonadComparison adj₁ adj₂ α).app X ≫
        (adj₂.toComonad : D ⥤ D).map (H.map f) :=
  (Adjunction.comonadComparison adj₁ adj₂ α).naturality f

example (α : G ⋙ L₂ ≅ L₁ ⋙ H) (X : B) :
    (Adjunction.comonadComparison adj₁ adj₂ α).app X ≫ adj₂.counit.app (H.obj X) =
      H.map (adj₁.counit.app X) :=
  Adjunction.comonadComparison_counit adj₁ adj₂ α X

/-- The counit and comultiplication laws lift an Eilenberg–Moore coalgebra of `adj₁.toComonad`
on `A.A` to one of `adj₂.toComonad` on `H.obj A.A`, with structure map
`H.map A.a ≫ (comonadComparison adj₁ adj₂ α).app A.A`. -/
def liftCoalgebra (α : G ⋙ L₂ ≅ L₁ ⋙ H) (Z : adj₁.toComonad.Coalgebra) :
    adj₂.toComonad.Coalgebra where
  A := H.obj Z.A
  a := H.map Z.a ≫ (Adjunction.comonadComparison adj₁ adj₂ α).app Z.A
  counit := by
    rw [Category.assoc, Adjunction.comonadComparison_counit, ← H.map_comp, Z.counit, H.map_id]
  coassoc := by
    have hnat := (Adjunction.comonadComparison adj₁ adj₂ α).naturality Z.a
    simp only [Functor.comp_map] at hnat
    rw [Category.assoc, Adjunction.comonadComparison_comultiplication, ← H.map_comp_assoc,
      Z.coassoc, H.map_comp_assoc, reassoc_of% hnat, Functor.map_comp, Category.assoc]

example (α : G ⋙ L₂ ≅ L₁ ⋙ H) (Z : adj₁.toComonad.Coalgebra) :
    (liftCoalgebra adj₁ adj₂ α Z).a ≫ adj₂.toComonad.ε.app (H.obj Z.A) = 𝟙 (H.obj Z.A) :=
  (liftCoalgebra adj₁ adj₂ α Z).counit

-- Lifting a cofree coalgebra uses the comultiplication of the first comonad.
example (α : G ⋙ L₂ ≅ L₁ ⋙ H) (X : B) :
    (liftCoalgebra adj₁ adj₂ α ((Comonad.cofree adj₁.toComonad).obj X)).a =
      H.map (adj₁.toComonad.δ.app X) ≫
        (Adjunction.comonadComparison adj₁ adj₂ α).app (adj₁.toComonad.obj X) :=
  rfl

-- The identity square of one adjunction gives identity components.
example (X : B) :
    (Adjunction.comonadComparison (G := 𝟭 A) (H := 𝟭 B) adj₁ adj₁ (Iso.refl L₁)).app X =
      𝟙 (L₁.obj (R₁.obj X)) :=
  Adjunction.comonadComparison_id_app adj₁ X

end Comparison

section Triple

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
variable {F : C ⥤ D} {G : D ⥤ C} {H : C ⥤ D} (t : Adjunction.Triple F G H)

example (X : C) :
    (conjugateEquiv (t.adj₁.comp t.adj₂) Adjunction.id t.adj₁.unit).app X =
      t.adj₂.counit.app X := by
  rw [t.conjugateEquiv_unit_eq_counit]

-- The inverse direction of the conjugate correspondence returns the unit.
example :
    (conjugateEquiv (t.adj₁.comp t.adj₂) Adjunction.id).symm t.adj₂.counit = t.adj₁.unit := by
  rw [← t.conjugateEquiv_unit_eq_counit, Equiv.symm_apply_apply]

example [HasFiniteLimits C] : HasLimitsOfShape WalkingParallelPair t.adj₂.toComonad.Coalgebra :=
  t.hasLimitsOfShape_coalgebra WalkingParallelPair

example {J : Type} [SmallCategory J] (K : J ⥤ C) [HasLimit K] :
    PreservesLimit K (t.adj₂.toComonad : C ⥤ C) := by
  have : PreservesLimitsOfSize.{0, 0} (t.adj₂.toComonad : C ⥤ C) :=
    t.preservesLimitsOfSize_comonad
  infer_instance

end Triple

section Comonadicity

variable {C : Type u₁} {D : Type u₂} [Category.{v} C] [Category.{v} D]
variable {F : C ⥤ D} {G : D ⥤ C} {H : C ⥤ D} (t : Adjunction.Triple F G H)

-- Faithfulness and balancedness supply the reflection of isomorphisms.
example [G.Faithful] [Balanced D] [HasEqualizers D] :
    (Comonad.comparison t.adj₂).IsEquivalence := by
  have : Comonad.HasEqualizerOfIsCosplitPair G := ⟨fun _ _ _ => inferInstance⟩
  exact t.isEquivalence_comonadComparison

-- A concrete triple of identity functors of `Type u`.
example : (Comonad.comparison (Adjunction.id : 𝟭 (Type u) ⊣ 𝟭 (Type u))).IsEquivalence := by
  have : Comonad.HasEqualizerOfIsCosplitPair (𝟭 (Type u)) := ⟨fun _ _ _ => inferInstance⟩
  exact (Adjunction.Triple.mk Adjunction.id Adjunction.id).isEquivalence_comonadComparison

end Comonadicity

end MathlibExtTest.CategoryTheory.Adjunction.ComonadComparisonTests
