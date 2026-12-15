/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionChainMapBase

/-!
# Original object maps and native homotopy classes of resolution maps

The actual native augmented lift gives the forward map. Native
comparison and the original cokernel augmentation prove it bijective.
Its inverse therefore reads the earned base of every actual chain-map
representative, with identity, composition and additive laws. No family
of resolutions or supplied comparison is required.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
variable (S : ProjectiveResolution Z)

/-- An actual resolution chain map is homotopic to the native lift of its original base. -/
theorem quotient_lift_chainBaseMap (u : P.complex ⟶ Q.complex) :
    (HomotopyCategory.quotient C _).map (liftHom (chainBaseMap P Q u) P Q).hom =
      (HomotopyCategory.quotient C _).map u :=
  HomotopyCategory.eq_of_homotopy _ _
    (liftHomotopy (chainBaseMap P Q u) _ _
      (liftHom (chainBaseMap P Q u) P Q).hom_comp_π (homOfChainMap P Q u).hom_comp_π)

/-- Native lifts identify the original object morphisms with actual native homotopy classes. -/
def resolutionHomEquiv : (X ⟶ Y) ≃
    ((HomotopyCategory.quotient C _).obj P.complex ⟶
      (HomotopyCategory.quotient C _).obj Q.complex) :=
  Equiv.ofBijective (fun f => (HomotopyCategory.quotient C _).map (liftHom f P Q).hom) (by
    constructor
    · intro f g h
      have H := HomotopyCategory.homotopyOfEq _ _ h
      have hb := chainBaseMap_eq_of_homotopy P Q H
      simpa only [chainBaseMap_of_hom] using hb
    · intro α
      obtain ⟨u, hu⟩ := Functor.map_surjective (HomotopyCategory.quotient C _) α
      exact ⟨chainBaseMap P Q u, (quotient_lift_chainBaseMap P Q u).trans hu⟩)

@[simp] theorem resolutionHomEquiv_apply (f : X ⟶ Y) :
    resolutionHomEquiv P Q f = (HomotopyCategory.quotient C _).map (liftHom f P Q).hom := rfl

/-- The inverse reads the original cokernel base of any actual chain-map representative. -/
theorem resolutionHomEquiv_symm_quotient (u : P.complex ⟶ Q.complex) :
    (resolutionHomEquiv P Q).symm ((HomotopyCategory.quotient C _).map u) =
      chainBaseMap P Q u := by
  apply (resolutionHomEquiv P Q).injective
  rw [Equiv.apply_symm_apply, resolutionHomEquiv_apply, quotient_lift_chainBaseMap]

/-- An original augmented morphism represents exactly its given original object map. -/
theorem resolutionHomEquiv_of_hom {f : X ⟶ Y} (φ : ProjectiveResolution.Hom P Q f) :
    resolutionHomEquiv P Q f = (HomotopyCategory.quotient C _).map φ.hom := by
  rw [resolutionHomEquiv_apply]
  exact HomotopyCategory.eq_of_homotopy _ _
    (liftHomotopy f _ _ (liftHom f P Q).hom_comp_π φ.hom_comp_π)

@[simp] theorem resolutionHomEquiv_id : resolutionHomEquiv P P (𝟙 X) = 𝟙 _ := by
  rw [resolutionHomEquiv_apply, liftHom_hom,
    ← (HomotopyCategory.quotient C _).map_id]
  exact HomotopyCategory.eq_of_homotopy _ _ (liftIdHomotopy X P)

/-- The original morphism composition is actual composition of native homotopy classes. -/
theorem resolutionHomEquiv_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    resolutionHomEquiv P S (f ≫ g) = resolutionHomEquiv P Q f ≫ resolutionHomEquiv Q S g := by
  rw [resolutionHomEquiv_apply, resolutionHomEquiv_apply, resolutionHomEquiv_apply,
    liftHom_hom, liftHom_hom, liftHom_hom, ← (HomotopyCategory.quotient C _).map_comp]
  exact HomotopyCategory.eq_of_homotopy _ _ (liftCompHomotopy f g P Q S)

/-- The native inverse retains composition without choosing new resolution representatives. -/
theorem resolutionHomEquiv_symm_comp
    (α : (HomotopyCategory.quotient C _).obj P.complex ⟶
      (HomotopyCategory.quotient C _).obj Q.complex)
    (β : (HomotopyCategory.quotient C _).obj Q.complex ⟶
      (HomotopyCategory.quotient C _).obj S.complex) :
    (resolutionHomEquiv P S).symm (α ≫ β) =
      (resolutionHomEquiv P Q).symm α ≫ (resolutionHomEquiv Q S).symm β := by
  apply (resolutionHomEquiv P S).injective
  rw [Equiv.apply_symm_apply, resolutionHomEquiv_comp,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Native homotopies make the original lift map additive. -/
theorem resolutionHomEquiv_add (f g : X ⟶ Y) :
    resolutionHomEquiv P Q (f + g) = resolutionHomEquiv P Q f + resolutionHomEquiv P Q g := by
  rw [resolutionHomEquiv_apply, resolutionHomEquiv_apply, resolutionHomEquiv_apply,
    ← (HomotopyCategory.quotient C _).map_add]
  have h : ((liftHom f P Q).hom + (liftHom g P Q).hom) ≫ Q.π =
      P.π ≫ (ChainComplex.single₀ C).map (f + g) := by
    rw [Preadditive.add_comp, (liftHom f P Q).hom_comp_π, (liftHom g P Q).hom_comp_π,
      ← Preadditive.comp_add, ← (ChainComplex.single₀ C).map_add]
  exact HomotopyCategory.eq_of_homotopy _ _
    (liftHomotopy (f + g) _ _ (liftHom (f + g) P Q).hom_comp_π h)

/-- The actual original object-map correspondence is an additive equivalence. -/
def resolutionHomAddEquiv : (X ⟶ Y) ≃+
    ((HomotopyCategory.quotient C _).obj P.complex ⟶
      (HomotopyCategory.quotient C _).obj Q.complex) where
  toEquiv := resolutionHomEquiv P Q
  map_add' := resolutionHomEquiv_add P Q

@[simp] theorem resolutionHomEquiv_zero : resolutionHomEquiv P Q (0 : X ⟶ Y) = 0 :=
  (resolutionHomAddEquiv P Q).map_zero

/-- Homotopy-class addition is read as the original object-map addition by the same inverse. -/
theorem resolutionHomEquiv_symm_add
    (α β : (HomotopyCategory.quotient C _).obj P.complex ⟶
      (HomotopyCategory.quotient C _).obj Q.complex) :
    (resolutionHomEquiv P Q).symm (α + β) =
      (resolutionHomEquiv P Q).symm α + (resolutionHomEquiv P Q).symm β :=
  (resolutionHomAddEquiv P Q).symm.map_add α β

end CategoryTheory.ProjectiveResolution
