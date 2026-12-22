/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeStageMaps
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Subobject.FactorThru

/-! # The genuine native infinity page and its original cycle and boundary subobjects -/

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

/-- The genuine infinity cycle subobject is the intersection of the actual native cycle stages. -/
def nativeInfinityCycles (E : SpectralSequence C c r₀) (pq : κ) :
    Subobject ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq) := ⨅ k, nativeCycles E pq k

/-- The genuine infinity boundary subobject is the union of the actual native boundary stages. -/
def nativeInfinityBoundaries (E : SpectralSequence C c r₀) (pq : κ) :
    Subobject ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq) := ⨆ k, nativeBoundaries E pq k

/-- Every actual finite boundary lies in every actual finite cycle stage, so the
genuine boundary union lies in the genuine cycle intersection. -/
theorem nativeInfinityBoundaries_le_cycles (E : SpectralSequence C c r₀) (pq : κ) :
    nativeInfinityBoundaries E pq ≤ nativeInfinityCycles E pq := by
  apply iSup_le
  intro i
  apply le_iInf
  intro j
  exact nativeBoundaries_le_cycles_all E pq i j

/-- The original infinity boundary-to-cycle inclusion. -/
def nativeInfinityBoundaryInclusion (E : SpectralSequence C c r₀) (pq : κ) :
    (nativeInfinityBoundaries E pq : C) ⟶ (nativeInfinityCycles E pq : C) :=
  Subobject.ofLE _ _ (nativeInfinityBoundaries_le_cycles E pq)

/-- The genuine infinity page is the native cokernel of the original boundary
union inside the original cycle intersection. -/
def nativeInfinityPage (E : SpectralSequence C c r₀) (pq : κ) : C :=
  cokernel (nativeInfinityBoundaryInclusion E pq)

/-- The original projection from genuine infinity cycles to the genuine infinity page. -/
def nativeInfinityPageProjection (E : SpectralSequence C c r₀) (pq : κ) :
    (nativeInfinityCycles E pq : C) ⟶ nativeInfinityPage E pq :=
  cokernel.π (nativeInfinityBoundaryInclusion E pq)

instance nativeInfinityPageProjection_epi (E : SpectralSequence C c r₀) (pq : κ) :
    Epi (nativeInfinityPageProjection E pq) := by
  dsimp [nativeInfinityPageProjection]
  infer_instance

@[reassoc (attr := simp)]
theorem nativeInfinityBoundaryInclusion_arrow (E : SpectralSequence C c r₀) (pq : κ) :
    nativeInfinityBoundaryInclusion E pq ≫ (nativeInfinityCycles E pq).arrow =
      (nativeInfinityBoundaries E pq).arrow := Subobject.ofLE_arrow _

@[reassoc (attr := simp)]
theorem nativeInfinityBoundaryInclusion_projection (E : SpectralSequence C c r₀) (pq : κ) :
    nativeInfinityBoundaryInclusion E pq ≫ nativeInfinityPageProjection E pq = 0 :=
  cokernel.condition _

/-- The genuine infinity cycles include in each original finite cycle stage. -/
def nativeInfinityCyclesToStage (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    (nativeInfinityCycles E pq : C) ⟶ (nativeCycles E pq k : C) :=
  Subobject.ofLE _ _ (iInf_le (nativeCycles E pq) k)

/-- Each original finite boundary maps into the genuine boundary union. -/
def nativeBoundaryStageToInfinity (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    (nativeBoundaries E pq k : C) ⟶ (nativeInfinityBoundaries E pq : C) :=
  Subobject.ofLE _ _ (le_iSup (nativeBoundaries E pq) k)

end CategoryTheory.SpectralSequence
