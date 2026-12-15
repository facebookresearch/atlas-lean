/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.Tactic

/-! # Isomorphisms from actual native pagewise isomorphisms -/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v w

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {E F : SpectralSequence C c r₀}

/-- Pagewise isomorphisms that respect the actual successor homology charts
give an isomorphism of native spectral sequences. -/
def nativePagewiseIso
    (e : ∀ (r : ℤ) (hr : r₀ ≤ r), E.page r hr ≅ F.page r hr)
    (h : ∀ (r r' : ℤ) (p : κ) (hrr' : r + 1 = r') (hr : r₀ ≤ r),
      HomologicalComplex.homologyMap (e r hr).hom p ≫ (F.iso r r' p hrr' hr).hom =
        (E.iso r r' p hrr' hr).hom ≫ (e r' (by omega)).hom.f p) : E ≅ F where
  hom := { hom r hr := (e r hr).hom, comm := h }
  inv :=
    { hom r hr := (e r hr).inv
      comm r r' p hrr' hr := by
        apply (cancel_epi (HomologicalComplex.homologyMap (e r hr).hom p)).1
        rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp,
          Iso.hom_inv_id, HomologicalComplex.homologyMap_id, Category.id_comp,
          ← Category.assoc, h r r' p hrr' hr, Category.assoc]
        have hi : (e r' (by omega)).hom.f p ≫ (e r' (by omega)).inv.f p = 𝟙 _ := by
          change ((e r' (by omega)).hom ≫ (e r' (by omega)).inv).f p = (𝟙 _).f p
          rw [Iso.hom_inv_id]
        rw [hi, Category.comp_id] }
  hom_inv_id := by
    apply SpectralSequence.hom_ext
    intro r hr
    exact (e r hr).hom_inv_id
  inv_hom_id := by
    apply SpectralSequence.hom_ext
    intro r hr
    exact (e r hr).inv_hom_id

@[simp]
theorem nativePagewiseIso_hom_hom
    (e : ∀ (r : ℤ) (hr : r₀ ≤ r), E.page r hr ≅ F.page r hr)
    (h : ∀ (r r' : ℤ) (p : κ) (hrr' : r + 1 = r') (hr : r₀ ≤ r),
      HomologicalComplex.homologyMap (e r hr).hom p ≫ (F.iso r r' p hrr' hr).hom =
        (E.iso r r' p hrr' hr).hom ≫ (e r' (by omega)).hom.f p)
    (r : ℤ) (hr : r₀ ≤ r) :
    (nativePagewiseIso e h).hom.hom r hr = (e r hr).hom := rfl

@[simp]
theorem nativePagewiseIso_inv_hom
    (e : ∀ (r : ℤ) (hr : r₀ ≤ r), E.page r hr ≅ F.page r hr)
    (h : ∀ (r r' : ℤ) (p : κ) (hrr' : r + 1 = r') (hr : r₀ ≤ r),
      HomologicalComplex.homologyMap (e r hr).hom p ≫ (F.iso r r' p hrr' hr).hom =
        (E.iso r r' p hrr' hr).hom ≫ (e r' (by omega)).hom.f p)
    (r : ℤ) (hr : r₀ ≤ r) :
    (nativePagewiseIso e h).inv.hom r hr = (e r hr).inv := rfl

end CategoryTheory.SpectralSequence
