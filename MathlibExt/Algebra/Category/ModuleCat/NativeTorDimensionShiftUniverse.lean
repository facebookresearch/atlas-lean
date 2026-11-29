/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.NativeTorFlatUniverse
public import MathlibExt.Algebra.Category.ModuleCat.NativeTorLongExactUniverse

/-!
# Tor dimension shifting through a flat middle coefficient

Let `0 → A → B → C → 0` be a short exact sequence over a commutative ring, with `B`
flat. For every `n : ℕ`, the native connecting homomorphism identifies
`Tor_{n+2}(M,C)` with `Tor_{n+1}(M,A)`. Native Tor symmetry gives the corresponding
comparison `Tor_{n+2}(C,N) ≅ Tor_{n+1}(A,N)`.

These comparisons are natural in the arbitrary remaining coefficient and in morphisms
of short exact sequences with flat middle terms. Positive-degree Tor vanishing of the
flat middle term supplies both neighboring zero groups. The scalar universe and the
coefficient lift height are independent.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.UniverseTensor

universe u v

namespace ModuleCat.UniverseTensor

variable (R : Type u) [CommRing R]

/-- If the middle coefficient of a short exact sequence is flat, the native connecting
map is an isomorphism in every positive target degree. -/
theorem nativeTorConnecting_isIso_of_flat_middle (M : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₂] (n : ℕ) :
    IsIso (nativeTorConnecting R M S hS (n + 1)) := by
  have hhigh := nativeTor_isZero_succ_of_flat_right R M S.X₂ (n + 1)
  have hlow := nativeTor_isZero_succ_of_flat_right R M S.X₂ n
  exact nativeTorConnecting_isIso R M S hS (n + 1) hhigh (hlow.eq_of_tgt _ _)

/-- Flatness of the middle coefficient also makes the native first-variable connecting
map an isomorphism in every positive target degree. -/
theorem nativeTorConnectingFirst_isIso_of_flat_middle (N : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₂] (n : ℕ) :
    IsIso (nativeTorConnectingFirst R N S hS (n + 1)) := by
  letI := nativeTorConnecting_isIso_of_flat_middle R N S hS n
  dsimp only [nativeTorConnectingFirst]
  infer_instance

/-- The native boundary of `0 → A → B → C → 0` with flat `B` gives
`Tor_{n+2}(M,C) ≅ Tor_{n+1}(M,A)`, for an arbitrary coefficient `M`. -/
def nativeTorDimensionShiftIso (M : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₂] (n : ℕ) :
    (((Tor (ModuleCat.{max u v} R) (n + 2)).obj M).obj S.X₃) ≅
      (((Tor (ModuleCat.{max u v} R) (n + 1)).obj M).obj S.X₁) := by
  letI := nativeTorConnecting_isIso_of_flat_middle R M S hS n
  exact asIso (nativeTorConnecting R M S hS (n + 1))

/-- The forward dimension-shift map is the specified native connecting homomorphism. -/
@[simp]
theorem nativeTorDimensionShiftIso_hom (M : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₂] (n : ℕ) :
    (nativeTorDimensionShiftIso R M S hS n).hom =
      nativeTorConnecting R M S hS (n + 1) := rfl

/-- Native first-variable boundaries through a flat middle term give
`Tor_{n+2}(C,N) ≅ Tor_{n+1}(A,N)` for arbitrary `N`. -/
def nativeTorDimensionShiftFirstIso (N : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₂] (n : ℕ) :
    (((Tor (ModuleCat.{max u v} R) (n + 2)).obj S.X₃).obj N) ≅
      (((Tor (ModuleCat.{max u v} R) (n + 1)).obj S.X₁).obj N) := by
  letI := nativeTorConnectingFirst_isIso_of_flat_middle R N S hS n
  exact asIso (nativeTorConnectingFirst R N S hS (n + 1))

/-- The forward first-variable dimension shift is the specified native boundary. -/
@[simp]
theorem nativeTorDimensionShiftFirstIso_hom (N : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₂] (n : ℕ) :
    (nativeTorDimensionShiftFirstIso R N S hS n).hom =
      nativeTorConnectingFirst R N S hS (n + 1) := rfl

/-- Dimension shifting in the resolved coefficient is natural in the other coefficient. -/
def nativeTorDimensionShiftNatIso
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₂] (n : ℕ) :
    (Tor (ModuleCat.{max u v} R) (n + 2)).flip.obj S.X₃ ≅
      (Tor (ModuleCat.{max u v} R) (n + 1)).flip.obj S.X₁ :=
  NatIso.ofComponents (fun M => nativeTorDimensionShiftIso R M S hS n)
    (fun {M M'} f => nativeTorConnecting_naturality_coefficient R f S hS (n + 1))

/-- Evaluation of the coefficient-natural comparison gives the native dimension shift. -/
@[simp]
theorem nativeTorDimensionShiftNatIso_app
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₂] (n : ℕ) (M : ModuleCat.{max u v} R) :
    (nativeTorDimensionShiftNatIso R S hS n).app M =
      nativeTorDimensionShiftIso R M S hS n := rfl

/-- First-variable dimension shifting is natural in the arbitrary second coefficient. -/
def nativeTorDimensionShiftFirstNatIso
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₂] (n : ℕ) :
    (Tor (ModuleCat.{max u v} R) (n + 2)).obj S.X₃ ≅
      (Tor (ModuleCat.{max u v} R) (n + 1)).obj S.X₁ :=
  NatIso.ofComponents (fun N => nativeTorDimensionShiftFirstIso R N S hS n)
    (fun {N N'} g => nativeTorConnectingFirst_naturality_coefficient R g S hS (n + 1))

/-- Evaluation of the first-variable coefficient comparison gives its native boundary iso. -/
@[simp]
theorem nativeTorDimensionShiftFirstNatIso_app
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact)
    [Module.Flat R S.X₂] (n : ℕ) (N : ModuleCat.{max u v} R) :
    (nativeTorDimensionShiftFirstNatIso R S hS n).app N =
      nativeTorDimensionShiftFirstIso R N S hS n := rfl

/-- A morphism of short exact sequences with flat middle terms commutes with the forward
native dimension-shift maps in every positive target degree. -/
@[reassoc]
theorem nativeTorDimensionShiftIso_hom_naturality_sequence (M : ModuleCat.{max u v} R)
    {S S' : ShortComplex (ModuleCat.{max u v} R)} (f : S ⟶ S')
    (hS : S.ShortExact) (hS' : S'.ShortExact)
    [Module.Flat R S.X₂] [Module.Flat R S'.X₂] (n : ℕ) :
    ((Tor (ModuleCat.{max u v} R) (n + 2)).obj M).map f.τ₃ ≫
        (nativeTorDimensionShiftIso R M S' hS' n).hom =
      (nativeTorDimensionShiftIso R M S hS n).hom ≫
        ((Tor (ModuleCat.{max u v} R) (n + 1)).obj M).map f.τ₁ :=
  nativeTorConnecting_naturality_sequence R M f hS hS' (n + 1)

/-- Sequence naturality also holds for the inverse native dimension-shift maps. -/
@[reassoc]
theorem nativeTorDimensionShiftIso_inv_naturality_sequence (M : ModuleCat.{max u v} R)
    {S S' : ShortComplex (ModuleCat.{max u v} R)} (f : S ⟶ S')
    (hS : S.ShortExact) (hS' : S'.ShortExact)
    [Module.Flat R S.X₂] [Module.Flat R S'.X₂] (n : ℕ) :
    ((Tor (ModuleCat.{max u v} R) (n + 1)).obj M).map f.τ₁ ≫
        (nativeTorDimensionShiftIso R M S' hS' n).inv =
      (nativeTorDimensionShiftIso R M S hS n).inv ≫
        ((Tor (ModuleCat.{max u v} R) (n + 2)).obj M).map f.τ₃ := by
  rw [← cancel_mono (nativeTorDimensionShiftIso R M S' hS' n).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [nativeTorDimensionShiftIso_hom_naturality_sequence R M f hS hS' n]
  simp only [Iso.inv_hom_id_assoc]

/-- First-variable dimension shifts commute with the endpoint maps of a morphism of
short exact sequences with flat middle terms. -/
@[reassoc]
theorem nativeTorDimensionShiftFirstIso_hom_naturality_sequence (N : ModuleCat.{max u v} R)
    {S S' : ShortComplex (ModuleCat.{max u v} R)} (f : S ⟶ S')
    (hS : S.ShortExact) (hS' : S'.ShortExact)
    [Module.Flat R S.X₂] [Module.Flat R S'.X₂] (n : ℕ) :
    ((Tor (ModuleCat.{max u v} R) (n + 2)).map f.τ₃).app N ≫
        (nativeTorDimensionShiftFirstIso R N S' hS' n).hom =
      (nativeTorDimensionShiftFirstIso R N S hS n).hom ≫
        ((Tor (ModuleCat.{max u v} R) (n + 1)).map f.τ₁).app N :=
  nativeTorConnectingFirst_naturality_sequence R N f hS hS' (n + 1)

/-- First-variable inverse dimension shifts satisfy the same sequence naturality square. -/
@[reassoc]
theorem nativeTorDimensionShiftFirstIso_inv_naturality_sequence (N : ModuleCat.{max u v} R)
    {S S' : ShortComplex (ModuleCat.{max u v} R)} (f : S ⟶ S')
    (hS : S.ShortExact) (hS' : S'.ShortExact)
    [Module.Flat R S.X₂] [Module.Flat R S'.X₂] (n : ℕ) :
    ((Tor (ModuleCat.{max u v} R) (n + 1)).map f.τ₁).app N ≫
        (nativeTorDimensionShiftFirstIso R N S' hS' n).inv =
      (nativeTorDimensionShiftFirstIso R N S hS n).inv ≫
        ((Tor (ModuleCat.{max u v} R) (n + 2)).map f.τ₃).app N := by
  rw [← cancel_mono (nativeTorDimensionShiftFirstIso R N S' hS' n).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [nativeTorDimensionShiftFirstIso_hom_naturality_sequence R N f hS hS' n]
  simp only [Iso.inv_hom_id_assoc]

end ModuleCat.UniverseTensor
