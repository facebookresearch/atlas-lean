/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Mod.SymmetricLaxTransport
public import MathlibExt.AlgebraicTopology.ModelCategory.QuillenAdjunction

/-!
# Quillen structure on actual lax module transport

Use the full existing module models and their created fibrations and weak
equivalences. Preservation is proved for the constructed module functor.
This does not assert the additional weak left-comparison or Quillen
equivalence conclusions of Schwede--Shipley's weak-monoidal theorem.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u₁ u₂ v₁ v₂

open CategoryTheory MonoidalCategory HomotopicalAlgebra
open scoped CategoryTheory.Obj

namespace CategoryTheory.SymmetricLaxModuleTransport

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D]
  (G : D ⥤ C) [G.LaxMonoidal]
  {A : Mon C} {B : Mon D}
  (u : A ⟶ (Functor.mapMon G).obj B)
  [ModelCategory C] [ModelCategory D]
  [ModelCategory (Mod C A.X)] [ModelCategory (Mod D B.X)]
  {F : C ⥤ D}

/-- Created module fibrations are preserved by the actual functor. -/
theorem rightFunctor_preservesFibrations
    (adj : F ⊣ G) [adj.IsQuillenAdjunction]
    (createdFibC : ∀ {M N : Mod C A.X} (f : M ⟶ N),
      fibrations (Mod C A.X) f ↔ fibrations C f.hom)
    (createdFibD : ∀ {M N : Mod D B.X} (f : M ⟶ N),
      fibrations (Mod D B.X) f ↔ fibrations D f.hom) :
    PreservesFibrations (rightFunctor G u) := by
  intro M N f hf
  apply (createdFibC ((rightFunctor G u).map f)).mpr
  change fibrations C (G.map f.hom)
  exact Adjunction.IsQuillenAdjunction.preservesFibrations
    (adj := adj) f.hom ((createdFibD f).mp hf)

/-- Created module trivial fibrations are preserved by the actual functor. -/
theorem rightFunctor_preservesTrivialFibrations
    (adj : F ⊣ G) [adj.IsQuillenAdjunction]
    (createdFibC : ∀ {M N : Mod C A.X} (f : M ⟶ N),
      fibrations (Mod C A.X) f ↔ fibrations C f.hom)
    (createdFibD : ∀ {M N : Mod D B.X} (f : M ⟶ N),
      fibrations (Mod D B.X) f ↔ fibrations D f.hom)
    (createdWeakC : ∀ {M N : Mod C A.X} (f : M ⟶ N),
      weakEquivalences (Mod C A.X) f ↔ weakEquivalences C f.hom)
    (createdWeakD : ∀ {M N : Mod D B.X} (f : M ⟶ N),
      weakEquivalences (Mod D B.X) f ↔ weakEquivalences D f.hom) :
    PreservesTrivialFibrations (rightFunctor G u) := by
  intro M N f hf
  have hG : trivialFibrations C (G.map f.hom) :=
    Adjunction.IsQuillenAdjunction.preservesTrivialFibrations
      (adj := adj) f.hom
      ⟨(createdFibD f).mp hf.1, (createdWeakD f).mp hf.2⟩
  exact
    ⟨(createdFibC ((rightFunctor G u).map f)).mpr hG.1,
      (createdWeakC ((rightFunctor G u).map f)).mpr hG.2⟩

variable [MonoidalClosed C] [MonoidalClosed D]

/-- The constructed ordinary module adjunction is Quillen for the actual
full created module models. -/
theorem moduleAdjunction_isQuillen
    (adj : F ⊣ G) [adj.IsQuillenAdjunction]
    (createdFibC : ∀ {M N : Mod C A.X} (f : M ⟶ N),
      fibrations (Mod C A.X) f ↔ fibrations C f.hom)
    (createdFibD : ∀ {M N : Mod D B.X} (f : M ⟶ N),
      fibrations (Mod D B.X) f ↔ fibrations D f.hom)
    (createdWeakC : ∀ {M N : Mod C A.X} (f : M ⟶ N),
      weakEquivalences (Mod C A.X) f ↔ weakEquivalences C f.hom)
    (createdWeakD : ∀ {M N : Mod D B.X} (f : M ⟶ N),
      weakEquivalences (Mod D B.X) f ↔ weakEquivalences D f.hom) :
    (moduleAdjunction G u adj).IsQuillenAdjunction :=
  Adjunction.IsQuillenAdjunction.mkOfPreservesFibrations
    (adj := moduleAdjunction G u adj)
    (rightFunctor_preservesFibrations G u adj createdFibC createdFibD)
    (rightFunctor_preservesTrivialFibrations G u adj
      createdFibC createdFibD createdWeakC createdWeakD)

end CategoryTheory.SymmetricLaxModuleTransport

end
