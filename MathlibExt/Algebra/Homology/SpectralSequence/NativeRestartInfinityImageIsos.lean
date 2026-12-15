/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeRestartInfinitySubobjects

/-! # Actual infinity image isomorphisms for the native finite-page restart -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ)

local notation "R" => E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
local notation "P" => Subobject.pullback (nativeCycles E pq N).arrow
local notation "p" => nativeFinitePageProjection E pq N
local notation "e₀" => nativeRestartPageXIso E pq N 0

/-- The actual original infinity-cycle image and restarted infinity-cycle image
are the same subobject through the original arithmetic initial-page chart. -/
def nativeRestartInfinityCyclesImageIso :
    ((Subobject.«exists» p).obj (P.obj (nativeInfinityCycles E pq)) : C) ≅
      ((Subobject.«exists» e₀.hom).obj (nativeInfinityCycles R pq) : C) where
  hom := Subobject.ofLE _ _ (nativeRestartInfinityCycles_eq_image E pq N).ge
  inv := Subobject.ofLE _ _ (nativeRestartInfinityCycles_eq_image E pq N).le
  hom_inv_id := by rw [Subobject.ofLE_comp_ofLE, Subobject.ofLE_refl]
  inv_hom_id := by rw [Subobject.ofLE_comp_ofLE, Subobject.ofLE_refl]

/-- The same original fixed-projection image equality holds for genuine infinity boundaries. -/
def nativeRestartInfinityBoundariesImageIso :
    ((Subobject.«exists» p).obj (P.obj (nativeInfinityBoundaries E pq)) : C) ≅
      ((Subobject.«exists» e₀.hom).obj (nativeInfinityBoundaries R pq) : C) where
  hom := Subobject.ofLE _ _ (nativeRestartInfinityBoundaries_eq_image E pq N).ge
  inv := Subobject.ofLE _ _ (nativeRestartInfinityBoundaries_eq_image E pq N).le
  hom_inv_id := by rw [Subobject.ofLE_comp_ofLE, Subobject.ofLE_refl]
  inv_hom_id := by rw [Subobject.ofLE_comp_ofLE, Subobject.ofLE_refl]

@[reassoc (attr := simp)]
theorem nativeRestartInfinityCyclesImageIso_arrow :
    (nativeRestartInfinityCyclesImageIso E pq N).hom ≫
        ((Subobject.«exists» e₀.hom).obj (nativeInfinityCycles R pq)).arrow =
      ((Subobject.«exists» p).obj (P.obj (nativeInfinityCycles E pq))).arrow :=
  Subobject.ofLE_arrow _

@[reassoc (attr := simp)]
theorem nativeRestartInfinityBoundariesImageIso_arrow :
    (nativeRestartInfinityBoundariesImageIso E pq N).hom ≫
        ((Subobject.«exists» e₀.hom).obj (nativeInfinityBoundaries R pq)).arrow =
      ((Subobject.«exists» p).obj (P.obj (nativeInfinityBoundaries E pq))).arrow :=
  Subobject.ofLE_arrow _

end CategoryTheory.SpectralSequence
