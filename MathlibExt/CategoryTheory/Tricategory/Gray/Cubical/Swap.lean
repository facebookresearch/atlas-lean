/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical

/-!
# Variable swap of cubical functors

Exchanging the two strict axis families reverses the entire interchanger
isomorphism. All five cubical laws follow by inversion of the original
source equations. The two source universe triples and the target triple
remain independent.

## References

* Nick Gurski, *An algebraic theory of tricategories*, Proposition 5.2.2.
-/

@[expose] public section

universe xA wA vA xB wB vB xC wC vC

namespace CategoryTheory.Gray

open Bicategory

section IsoChains

variable {E : Type*} [Category E]

/-- An isomorphism whose `hom` is an `eqToHom` has `eqToHom` for its `inv`. -/
private lemma iso_inv_of_hom_eq {X Y : E} {φ : X ≅ Y} {h : X = Y} (hh : φ.hom = eqToHom h) :
    φ.inv = eqToHom h.symm := by
  have hφ : φ = eqToIso h := Iso.ext hh
  rw [hφ]; simp

/-- Conjugating a naturality square by inverse isomorphisms exchanges its horizontal legs. -/
private lemma iso_conj_nat {X₀ X₁ X₂ Y₀ Y₁ Y₂ : E} (φ : X₀ ≅ Y₀) (ψ : X₂ ≅ Y₂)
    (a₁ : X₀ ⟶ X₁) (a₂ : X₁ ⟶ X₂) (b₁ : Y₀ ⟶ Y₁) (b₂ : Y₁ ⟶ Y₂)
    (h : a₁ ≫ a₂ ≫ ψ.hom = φ.hom ≫ b₁ ≫ b₂) :
    b₁ ≫ b₂ ≫ ψ.inv = φ.inv ≫ a₁ ≫ a₂ := by
  have h2 : φ.inv ≫ a₁ ≫ a₂ ≫ ψ.hom = b₁ ≫ b₂ := by rw [h]; simp
  have h3 : (b₁ ≫ b₂) ≫ ψ.inv = φ.inv ≫ (a₁ ≫ a₂) := by rw [← h2]; simp
  simpa using h3

/-- Invert a five-factor chain using the five inverse equations. -/
private lemma inv_of_comp5 {X₀ X₁ X₂ X₃ X₄ X₅ : E} (φ : X₀ ≅ X₅)
    {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} {d : X₃ ⟶ X₄} {e : X₄ ⟶ X₅}
    {a' : X₁ ⟶ X₀} {b' : X₂ ⟶ X₁} {c' : X₃ ⟶ X₂} {d' : X₄ ⟶ X₃} {e' : X₅ ⟶ X₄}
    (ha : a ≫ a' = 𝟙 X₀) (hb : b ≫ b' = 𝟙 X₁) (hc : c ≫ c' = 𝟙 X₂) (hd : d ≫ d' = 𝟙 X₃)
    (he : e ≫ e' = 𝟙 X₄) (h : φ.hom = a ≫ b ≫ c ≫ d ≫ e) :
    φ.inv = e' ≫ d' ≫ c' ≫ b' ≫ a' := by
  have key : φ.hom ≫ (e' ≫ d' ≫ c' ≫ b' ≫ a') = 𝟙 X₀ := by
    rw [h]
    simp only [Category.assoc]
    rw [← Category.assoc e e', he, Category.id_comp, ← Category.assoc d d', hd, Category.id_comp,
      ← Category.assoc c c', hc, Category.id_comp, ← Category.assoc b b', hb, Category.id_comp, ha]
  calc φ.inv = φ.inv ≫ 𝟙 X₀ := by simp
    _ = φ.inv ≫ φ.hom ≫ (e' ≫ d' ≫ c' ≫ b' ≫ a') := by rw [key]
    _ = e' ≫ d' ≫ c' ≫ b' ≫ a' := by simp

end IsoChains

section Swap

variable {A : Type vA} [Bicategory.{xA, wA} A] [Bicategory.Strict A]
variable {B : Type vB} [Bicategory.{xB, wB} B] [Bicategory.Strict B]
variable {C : Type vC} [Bicategory.{xC, wC} C] [Bicategory.Strict C]

/-- Exchange the two strict axis families and invert the original interchanger. -/
def CubicalData.swap {obj : A → B → C} (F : CubicalData A B C obj) :
    CubicalData B A C (fun b a => obj a b) where
  left a := F.right a
  right b := F.left b
  γ := fun {_ _} g {_ _} f => (F.γ f g).symm

omit [Bicategory.Strict A] [Bicategory.Strict B] in
/-- Variable swap preserves all five cubical laws by inversion of the original equations. -/
theorem IsCubical.swap {obj : A → B → C} {F : CubicalData A B C obj} (hF : IsCubical F) :
    IsCubical F.swap := by
  dsimp only [CubicalData.swap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b a a' f
    exact iso_inv_of_hom_eq (hF.γ_id_right f b)
  · intro b b' g a
    exact iso_inv_of_hom_eq (hF.γ_id_left g)
  · intro b b' g g' β a a' f f' α
    exact iso_conj_nat _ _ _ _ _ _ (hF.γ_naturality α β)
  · intro b b' b'' g k a a' f
    refine inv_of_comp5 (F.γ f (g ≫ k)) ?_ ?_ ?_ ?_ ?_ (hF.γ_comp_right f g k)
    · simp
    · exact Iso.hom_inv_id (whiskerLeftIso _ (F.γ f k))
    · simp
    · exact Iso.hom_inv_id (whiskerRightIso (F.γ f g) _)
    · simp
  · intro b b' g a a' a'' f h
    refine inv_of_comp5 (F.γ (f ≫ h) g) ?_ ?_ ?_ ?_ ?_ (hF.γ_comp_left f h g)
    · simp
    · exact Iso.hom_inv_id (whiskerRightIso (F.γ f g) _)
    · simp
    · exact Iso.hom_inv_id (whiskerLeftIso _ (F.γ h g))
    · simp

/-- Variable swap of a complete cubical functor, with independent universe triples. -/
def CubicalFunctor.swap {obj : A → B → C} (F : CubicalFunctor (A := A) (B := B) (C := C) obj) :
    CubicalFunctor (A := B) (B := A) (C := C) (fun b a => obj a b) where
  toCubicalData := F.toCubicalData.swap
  isCubical := F.isCubical.swap

end Swap

end CategoryTheory.Gray
