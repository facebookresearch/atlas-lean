/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.HomCongr
public import MathlibExt.CategoryTheory.Monoidal.ComonObjIsoMap

/-!
# Transport of signed coalgebra differentials

For an endomorphism `d` and a parity map `γ`, the tensor differential is
`d ⊗ id + γ ⊗ d`. The oddness equation makes its square zero whenever
`d² = 0`. Isomorphism transport preserves these equations together with
the counit and coderivation equations. The tensor product remains the
given tensor product of the ambient preadditive monoidal category.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory

universe u v

namespace CategoryTheory.SignedCoderivation

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The signed differential on a tensor square. -/
def tensorEnd {X : C} (γ d : X ⟶ X) : X ⊗ X ⟶ X ⊗ X :=
  (d ⊗ₘ 𝟙 X) + (γ ⊗ₘ d)

/-- Tensoring an additive inverse in the left factor negates the tensor map. -/
theorem neg_tensor {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    (-f) ⊗ₘ g = -(f ⊗ₘ g) := by
  have h := congrArg (fun a => a ⊗ₘ g) (add_neg_cancel f)
  rw [MonoidalPreadditive.add_tensor, MonoidalPreadditive.zero_tensor] at h
  exact (eq_neg_iff_add_eq_zero).mpr (by simpa only [add_comm] using h)

/-- Tensoring an additive inverse in the right factor negates the tensor map. -/
theorem tensor_neg {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    f ⊗ₘ (-g) = -(f ⊗ₘ g) := by
  have h := congrArg (fun a => f ⊗ₘ a) (add_neg_cancel g)
  rw [MonoidalPreadditive.tensor_add, MonoidalPreadditive.tensor_zero] at h
  exact (eq_neg_iff_add_eq_zero).mpr (by simpa only [add_comm] using h)

/-- An odd square-zero differential gives a square-zero signed tensor differential. -/
theorem tensorEnd_square {X : C} (γ d : X ⟶ X)
    (hdd : d ≫ d = 0) (hodd : γ ≫ d = -(d ≫ γ)) :
    tensorEnd γ d ≫ tensorEnd γ d = 0 := by
  simp only [tensorEnd, Preadditive.add_comp, Preadditive.comp_add,
    tensorHom_comp_tensorHom, hdd, hodd, Category.id_comp, Category.comp_id,
    MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero,
    neg_tensor, zero_add, add_zero, add_neg_cancel]

/-- The signed tensor differential is natural under a map preserving parity and boundary. -/
theorem tensorEnd_naturality {X Y : C} (γX dX : X ⟶ X) (γY dY : Y ⟶ Y)
    (f : X ⟶ Y) (hγ : γX ≫ f = f ≫ γY) (hd : dX ≫ f = f ≫ dY) :
    tensorEnd γX dX ≫ (f ⊗ₘ f) = (f ⊗ₘ f) ≫ tensorEnd γY dY := by
  simp only [tensorEnd, Preadditive.add_comp, Preadditive.comp_add,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, hγ, hd]

/-- The native hom-set transport restricted to an endomorphism. -/
def conjugate {X Y : C} (e : X ≅ Y) (f : X ⟶ X) : Y ⟶ Y := Iso.homCongr e e f

/-- The forward isomorphism intertwines an endomorphism and its conjugate. -/
@[reassoc]
theorem hom_conjugate {X Y : C} (e : X ≅ Y) (f : X ⟶ X) :
    e.hom ≫ conjugate e f = f ≫ e.hom := by
  simp only [conjugate, Iso.homCongr_apply, ← Category.assoc, e.hom_inv_id, Category.id_comp]

/-- The inverse isomorphism intertwines a conjugate with the original map. -/
@[reassoc]
theorem conjugate_inv {X Y : C} (e : X ≅ Y) (f : X ⟶ X) :
    conjugate e f ≫ e.inv = e.inv ≫ f := by
  simp only [conjugate, Iso.homCongr_apply, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- Conjugation preserves composition. -/
theorem conjugate_comp {X Y : C} (e : X ≅ Y) (f g : X ⟶ X) :
    conjugate e (f ≫ g) = conjugate e f ≫ conjugate e g := Iso.homCongr_comp e e e f g

/-- Conjugation preserves zero. -/
@[simp] theorem conjugate_zero {X Y : C} (e : X ≅ Y) : conjugate e (0 : X ⟶ X) = 0 := by
  simp only [conjugate, Iso.homCongr_apply, zero_comp, comp_zero]

/-- Conjugation preserves additive inverses. -/
@[simp] theorem conjugate_neg {X Y : C} (e : X ≅ Y) (f : X ⟶ X) :
    conjugate e (-f) = -(conjugate e f) := by
  simp only [conjugate, Iso.homCongr_apply, Preadditive.neg_comp, Preadditive.comp_neg]

/-- Conjugation preserves the identity endomorphism. -/
@[simp] theorem conjugate_id {X Y : C} (e : X ≅ Y) : conjugate e (𝟙 X) = 𝟙 Y := by
  simp only [conjugate, Iso.homCongr_apply, Category.id_comp, e.inv_hom_id]

/-- A square-zero endomorphism remains square-zero after conjugation. -/
theorem conjugate_square {X Y : C} (e : X ≅ Y) (d : X ⟶ X) (h : d ≫ d = 0) :
    conjugate e d ≫ conjugate e d = 0 := by
  rw [← conjugate_comp, h, conjugate_zero]

/-- An involution remains an involution after conjugation. -/
theorem conjugate_involution {X Y : C} (e : X ≅ Y) (γ : X ⟶ X) (h : γ ≫ γ = 𝟙 X) :
    conjugate e γ ≫ conjugate e γ = 𝟙 Y := by
  rw [← conjugate_comp, h, conjugate_id]

/-- The oddness equation is preserved by isomorphism transport. -/
theorem conjugate_odd {X Y : C} (e : X ≅ Y) (γ d : X ⟶ X)
    (h : γ ≫ d = -(d ≫ γ)) :
    conjugate e γ ≫ conjugate e d = -(conjugate e d ≫ conjugate e γ) := by
  rw [← conjugate_comp, h, conjugate_neg, conjugate_comp]

/-- Isomorphism transport intertwines the signed tensor differentials. -/
theorem hom_tensorEnd {X Y : C} (e : X ≅ Y) (γ d : X ⟶ X) :
    (e.hom ⊗ₘ e.hom) ≫ tensorEnd (conjugate e γ) (conjugate e d) =
      tensorEnd γ d ≫ (e.hom ⊗ₘ e.hom) :=
  (tensorEnd_naturality γ d (conjugate e γ) (conjugate e d) e.hom
    (hom_conjugate e γ).symm (hom_conjugate e d).symm).symm

/-- A counit-annihilating differential still annihilates the transported counit. -/
theorem conjugate_counit {X Y : C} (e : X ≅ Y) (d : X ⟶ X) (ε : X ⟶ 𝟙_ C)
    (h : d ≫ ε = 0) : conjugate e d ≫ (e.inv ≫ ε) = 0 := by
  rw [← Category.assoc, conjugate_inv, Category.assoc, h, comp_zero]

/-- The coderivation equation is preserved by the transported coproduct. -/
theorem conjugate_comul {X Y : C} (e : X ≅ Y) (γ d : X ⟶ X) (Δ : X ⟶ X ⊗ X)
    (h : d ≫ Δ = Δ ≫ tensorEnd γ d) :
    conjugate e d ≫ (e.inv ≫ Δ ≫ (e.hom ⊗ₘ e.hom)) =
      (e.inv ≫ Δ ≫ (e.hom ⊗ₘ e.hom)) ≫ tensorEnd (conjugate e γ) (conjugate e d) := by
  calc
    _ = e.inv ≫ (d ≫ Δ) ≫ (e.hom ⊗ₘ e.hom) := by
      rw [← Category.assoc, conjugate_inv]
      simp only [Category.assoc]
    _ = e.inv ≫ Δ ≫ tensorEnd γ d ≫ (e.hom ⊗ₘ e.hom) := by rw [h, Category.assoc]
    _ = _ := by rw [← hom_tensorEnd]; simp only [Category.assoc]

/-- The transported comonoid counit is annihilated by the conjugated boundary. -/
theorem ofIso_counit {X Y : C} [ComonObj X] (e : X ≅ Y) (d : X ⟶ X)
    (h : d ≫ ComonObj.counit (X := X) = 0) :
    letI : ComonObj Y := ComonObj.ofIso e
    conjugate e d ≫ ComonObj.counit (X := Y) = 0 :=
  conjugate_counit e d _ h

/-- The transported comonoid coproduct satisfies the conjugated coderivation equation. -/
theorem ofIso_comul {X Y : C} [ComonObj X] (e : X ≅ Y) (γ d : X ⟶ X)
    (h : d ≫ ComonObj.comul (X := X) = ComonObj.comul (X := X) ≫ tensorEnd γ d) :
    letI : ComonObj Y := ComonObj.ofIso e
    conjugate e d ≫ ComonObj.comul (X := Y) =
      ComonObj.comul (X := Y) ≫ tensorEnd (conjugate e γ) (conjugate e d) :=
  conjugate_comul e γ d _ h

end CategoryTheory.SignedCoderivation
