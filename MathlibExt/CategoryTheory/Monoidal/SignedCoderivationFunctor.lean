/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.SignedCoderivationTransport
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Functors and natural comparisons of signed coderivations

An additive oplax monoidal functor sends the signed tensor boundary to
the signed tensor boundary on its image. It preserves square-zero,
oddness, counit and coderivation equations. A monoidal natural
isomorphism gives the corresponding comonoid comparison and identifies
the transported endomorphisms by conjugation.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open Functor.OplaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.SignedCoderivation

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [MonoidalCategory D]
  [MonoidalPreadditive D]

/-- The oplax tensor comparison intertwines the signed tensor differentials. -/
theorem map_tensorEnd (F : C ⥤ D) [F.Additive] [F.OplaxMonoidal]
    {X : C} (γ d : X ⟶ X) :
    F.map (tensorEnd γ d) ≫ δ F X X =
      δ F X X ≫ tensorEnd (F.map γ) (F.map d) := by
  rw [tensorEnd, F.map_add, Preadditive.add_comp]
  rw [← Functor.OplaxMonoidal.δ_natural, ← Functor.OplaxMonoidal.δ_natural]
  simp only [F.map_id, tensorEnd, Preadditive.comp_add]

/-- Additive functors preserve the square-zero equation. -/
theorem map_square (F : C ⥤ D) [F.Additive] {X : C} (d : X ⟶ X)
    (h : d ≫ d = 0) : F.map d ≫ F.map d = 0 := by
  rw [← F.map_comp, h, F.map_zero]

/-- Functors preserve an involution. -/
theorem map_involution (F : C ⥤ D) {X : C} (γ : X ⟶ X)
    (h : γ ≫ γ = 𝟙 X) : F.map γ ≫ F.map γ = 𝟙 (F.obj X) := by
  rw [← F.map_comp, h, F.map_id]

/-- An additive functor preserves anticommutation with parity. -/
theorem map_odd (F : C ⥤ D) [F.Additive] {X : C} (γ d : X ⟶ X)
    (h : γ ≫ d = -(d ≫ γ)) : F.map γ ≫ F.map d = -(F.map d ≫ F.map γ) := by
  rw [← F.map_comp, h, F.map_neg, F.map_comp]

/-- The mapped differential annihilates the mapped counit. -/
theorem map_counit (F : C ⥤ D) [F.Additive] [F.OplaxMonoidal]
    {X : C} (d : X ⟶ X) (ε : X ⟶ 𝟙_ C) (h : d ≫ ε = 0) :
    F.map d ≫ (F.map ε ≫ η F) = 0 := by
  rw [← Category.assoc, ← F.map_comp, h, F.map_zero, zero_comp]

/-- The mapped coproduct satisfies the mapped signed coderivation equation. -/
theorem map_comul (F : C ⥤ D) [F.Additive] [F.OplaxMonoidal]
    {X : C} (γ d : X ⟶ X) (Δ : X ⟶ X ⊗ X)
    (h : d ≫ Δ = Δ ≫ tensorEnd γ d) :
    F.map d ≫ (F.map Δ ≫ δ F X X) =
      (F.map Δ ≫ δ F X X) ≫ tensorEnd (F.map γ) (F.map d) := by
  calc
    _ = F.map (d ≫ Δ) ≫ δ F X X := by rw [← Category.assoc, ← F.map_comp]
    _ = F.map Δ ≫ F.map (tensorEnd γ d) ≫ δ F X X := by rw [h, F.map_comp, Category.assoc]
    _ = _ := by rw [map_tensorEnd, ← Category.assoc]

/-- The image comonoid uses the native oplax comonoid structure. -/
theorem map_comonoid_counit (F : C ⥤ D) [F.Additive] [F.OplaxMonoidal]
    {X : C} [ComonObj X] (d : X ⟶ X) (h : d ≫ ComonObj.counit (X := X) = 0) :
    letI : ComonObj (F.obj X) := Functor.obj.instComonObj X F
    F.map d ≫ ComonObj.counit (X := F.obj X) = 0 :=
  map_counit F d _ h

/-- The native image comonoid retains the signed coderivation equation. -/
theorem map_comonoid_comul (F : C ⥤ D) [F.Additive] [F.OplaxMonoidal]
    {X : C} [ComonObj X] (γ d : X ⟶ X)
    (h : d ≫ ComonObj.comul (X := X) = ComonObj.comul (X := X) ≫ tensorEnd γ d) :
    letI : ComonObj (F.obj X) := Functor.obj.instComonObj X F
    F.map d ≫ ComonObj.comul (X := F.obj X) =
      ComonObj.comul (X := F.obj X) ≫ tensorEnd (F.map γ) (F.map d) :=
  map_comul F γ d _ h

/-- A mapped signed tensor boundary is square-zero. -/
theorem map_tensorEnd_square (F : C ⥤ D) [F.Additive] {X : C} (γ d : X ⟶ X)
    (hdd : d ≫ d = 0) (hodd : γ ≫ d = -(d ≫ γ)) :
    tensorEnd (F.map γ) (F.map d) ≫ tensorEnd (F.map γ) (F.map d) = 0 :=
  tensorEnd_square _ _ (map_square F d hdd) (map_odd F γ d hodd)

/-- A functor preserves a commuting map of boundaries. -/
theorem map_boundary_naturality (F : C ⥤ D) {X Y : C}
    (dX : X ⟶ X) (dY : Y ⟶ Y) (f : X ⟶ Y) (h : dX ≫ f = f ≫ dY) :
    F.map dX ≫ F.map f = F.map f ≫ F.map dY := by
  rw [← F.map_comp, h, F.map_comp]

/-- A functor preserves the naturality of signed tensor boundaries. -/
theorem map_tensorEnd_naturality (F : C ⥤ D) {X Y : C}
    (γX dX : X ⟶ X) (γY dY : Y ⟶ Y) (f : X ⟶ Y)
    (hγ : γX ≫ f = f ≫ γY) (hd : dX ≫ f = f ≫ dY) :
    tensorEnd (F.map γX) (F.map dX) ≫ (F.map f ⊗ₘ F.map f) =
      (F.map f ⊗ₘ F.map f) ≫ tensorEnd (F.map γY) (F.map dY) :=
  tensorEnd_naturality _ _ _ _ _ (map_boundary_naturality F γX γY f hγ)
    (map_boundary_naturality F dX dY f hd)

/-- The oplax image of a coproduct square is again a coproduct square. -/
theorem map_comul_naturality (F : C ⥤ D) [F.OplaxMonoidal] {X Y : C}
    (ΔX : X ⟶ X ⊗ X) (ΔY : Y ⟶ Y ⊗ Y) (f : X ⟶ Y)
    (h : f ≫ ΔY = ΔX ≫ (f ⊗ₘ f)) :
    F.map f ≫ (F.map ΔY ≫ δ F Y Y) =
      (F.map ΔX ≫ δ F X X) ≫ (F.map f ⊗ₘ F.map f) := by
  rw [← Category.assoc, ← F.map_comp, h, F.map_comp, Category.assoc,
    ← Functor.OplaxMonoidal.δ_natural, ← Category.assoc]

/-- The oplax image of a counit square includes the same unit comparison on both sides. -/
theorem map_counit_naturality (F : C ⥤ D) [F.OplaxMonoidal] {X Y : C}
    (εX : X ⟶ 𝟙_ C) (εY : Y ⟶ 𝟙_ C) (f : X ⟶ Y) (h : f ≫ εY = εX) :
    F.map f ≫ (F.map εY ≫ η F) = F.map εX ≫ η F := by
  rw [← Category.assoc, ← F.map_comp, h]

section NaturalIso

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
  (e : F ≅ G) [NatTrans.IsMonoidal e.hom]

/-- A monoidal natural isomorphism also respects the oplax unit comparisons. -/
@[reassoc]
theorem natIso_η : e.hom.app (𝟙_ C) ≫ η G = η F := by
  apply (cancel_epi (Functor.LaxMonoidal.ε F)).mp
  rw [← Category.assoc, NatTrans.IsMonoidal.unit,
    Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]

/-- A monoidal natural isomorphism respects the oplax tensor comparisons. -/
@[reassoc]
theorem natIso_δ (X Y : C) :
    e.hom.app (X ⊗ Y) ≫ δ G X Y =
      δ F X Y ≫ (e.hom.app X ⊗ₘ e.hom.app Y) := by
  apply (cancel_epi (Functor.LaxMonoidal.μ F X Y)).mp
  rw [← Category.assoc, NatTrans.IsMonoidal.tensor]
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    Functor.Monoidal.μ_δ_assoc, Category.id_comp]

/-- The component isomorphism conjugates mapped endomorphisms. -/
theorem natIso_conjugate {X : C} (d : X ⟶ X) :
    conjugate (e.app X) (F.map d) = G.map d := by
  apply (cancel_epi (e.hom.app X)).mp
  rw [hom_conjugate]
  exact e.hom.naturality d

/-- The component isomorphism compares mapped counit maps. -/
@[reassoc]
theorem natIso_counit {X : C} (ε : X ⟶ 𝟙_ C) :
    e.hom.app X ≫ (G.map ε ≫ η G) = F.map ε ≫ η F := by
  rw [← Category.assoc, ← e.hom.naturality, Category.assoc, natIso_η]

/-- The component isomorphism compares mapped comultiplications. -/
@[reassoc]
theorem natIso_comul {X : C} (Δ : X ⟶ X ⊗ X) :
    e.hom.app X ≫ (G.map Δ ≫ δ G X X) =
      (F.map Δ ≫ δ F X X) ≫ (e.hom.app X ⊗ₘ e.hom.app X) := by
  rw [← Category.assoc, ← e.hom.naturality, Category.assoc, natIso_δ,
    ← Category.assoc]

/-- The native comonoid image functors are naturally isomorphic. -/
def mapComonNatIso : F.mapComon ≅ G.mapComon :=
  NatIso.ofComponents
    (fun A => Comon.mkIso (e.app A.X)
      (natIso_counit e (ComonObj.counit (X := A.X)))
      (natIso_comul e (ComonObj.comul (X := A.X))))
    (fun f => by
      apply Comon.ext
      exact e.hom.naturality f.hom)

/-- The natural comonoid comparison has the original component map. -/
@[simp] theorem mapComonNatIso_hom (A : Comon C) :
    ((mapComonNatIso e).hom.app A).hom = e.hom.app A.X := rfl

/-- Signed tensor boundaries commute with the natural component comparison. -/
theorem natIso_tensorEnd {X : C} (γ d : X ⟶ X) :
    tensorEnd (F.map γ) (F.map d) ≫ (e.hom.app X ⊗ₘ e.hom.app X) =
      (e.hom.app X ⊗ₘ e.hom.app X) ≫ tensorEnd (G.map γ) (G.map d) :=
  tensorEnd_naturality _ _ _ _ _ (e.hom.naturality γ) (e.hom.naturality d)

end NaturalIso

/-- Native monoidal structure transport makes any natural isomorphism monoidal. -/
def transported_natIso_comparison {F G : C ⥤ D} [F.Monoidal] (e : F ≅ G) :
    letI : G.Monoidal := Functor.Monoidal.transport e
    F.mapComon ≅ G.mapComon := by
  letI : G.Monoidal := Functor.Monoidal.transport e
  letI : NatTrans.IsMonoidal e.hom := Functor.Monoidal.natTransIsMonoidal_of_transport e
  exact mapComonNatIso e

end CategoryTheory.SignedCoderivation
