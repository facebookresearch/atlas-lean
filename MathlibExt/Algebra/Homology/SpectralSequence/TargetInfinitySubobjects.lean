/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetFiniteSubobjects
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityMaps
public import MathlibExt.CategoryTheory.Subobject.CountableExactFunctor

/-! # Genuine native infinity subobjects under exact target functors

Preservation of small limits and colimits is a sufficient structural
hypothesis, covering the countable descending and ascending diagrams.
The cycle intersection uses the actual preserved countable wide-pullback
cone. The boundary union uses the original coproduct-image presentation.
Finite-stage comparisons identify the resulting subobjects with those of the
canonical mapped native spectral sequence.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD w

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [LocallySmall.{vC} C] [WellPowered.{vC} C] [HasWidePullbacks.{vC} C]
  [HasCoproducts.{vC} C] [HasColimitsOfShape (Discrete ℕ) C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D] [HasColimitsOfShape (Discrete ℕ) D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesLimitsOfSize.{0, 0} F] [PreservesColimitsOfSize.{0, 0} F]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

local instance {X Y : C} (f : X ⟶ Y) [Mono f] : Mono (F.map f) :=
  preserves_mono_of_preservesLimit F f

/-- The exact mapped finite-cycle arrow gives the native finite-cycle subobject. -/
theorem nativeTargetCycles_subobject (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    Subobject.mapByFunctor F (nativeCycles E pq k) =
      nativeCycles (F.mapSpectralSequence E) pq k := by
  calc
    _ = Subobject.mk (F.map (nativeCycles E pq k).arrow) := rfl
    _ = Subobject.mk (nativeCycles (F.mapSpectralSequence E) pq k).arrow :=
      Subobject.mk_eq_mk_of_comm _ _ (nativeTargetCyclesIso F E pq k)
        (nativeTargetCyclesIso_hom_arrow F E pq k)
    _ = _ := Subobject.mk_arrow _

/-- The exact mapped finite-boundary arrow gives the native finite-boundary subobject. -/
theorem nativeTargetBoundaries_subobject
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    Subobject.mapByFunctor F (nativeBoundaries E pq k) =
      nativeBoundaries (F.mapSpectralSequence E) pq k := by
  calc
    _ = Subobject.mk (F.map (nativeBoundaries E pq k).arrow) := rfl
    _ = Subobject.mk (nativeBoundaries (F.mapSpectralSequence E) pq k).arrow :=
      Subobject.mk_eq_mk_of_comm _ _ (nativeTargetBoundariesIso F E pq k)
        (nativeTargetBoundariesIso_hom_arrow F E pq k)
    _ = _ := Subobject.mk_arrow _

/-- The preserved original countable intersection is the actual mapped native infinity cycle. -/
theorem nativeTargetInfinityCycles_subobject (E : SpectralSequence C c r₀) (pq : κ) :
    Subobject.mapByFunctor F (nativeInfinityCycles E pq) =
      nativeInfinityCycles (F.mapSpectralSequence E) pq := by
  unfold nativeInfinityCycles
  rw [Subobject.mapByFunctor_iInf]
  exact iInf_congr (fun k => nativeTargetCycles_subobject F E pq k)

/-- The preserved original countable union is the actual mapped native infinity boundary. -/
theorem nativeTargetInfinityBoundaries_subobject
    (E : SpectralSequence C c r₀) (pq : κ) :
    Subobject.mapByFunctor F (nativeInfinityBoundaries E pq) =
      nativeInfinityBoundaries (F.mapSpectralSequence E) pq := by
  unfold nativeInfinityBoundaries
  rw [Subobject.mapByFunctor_iSup]
  exact iSup_congr (fun k => nativeTargetBoundaries_subobject F E pq k)

/-- The canonical infinity cycles comparison comes from the proved original subobject equality. -/
def nativeTargetInfinityCyclesIso (E : SpectralSequence C c r₀) (pq : κ) :
    F.obj (nativeInfinityCycles E pq : C) ≅
      (nativeInfinityCycles (F.mapSpectralSequence E) pq : D) :=
  Subobject.isoOfMkEqMk (F.map (nativeInfinityCycles E pq).arrow)
    (nativeInfinityCycles (F.mapSpectralSequence E) pq).arrow
    (by simpa only [Subobject.mapByFunctor, Subobject.mk_arrow] using
      nativeTargetInfinityCycles_subobject F E pq)

/-- The canonical infinity boundaries comparison comes from the proved original union equality. -/
def nativeTargetInfinityBoundariesIso (E : SpectralSequence C c r₀) (pq : κ) :
    F.obj (nativeInfinityBoundaries E pq : C) ≅
      (nativeInfinityBoundaries (F.mapSpectralSequence E) pq : D) :=
  Subobject.isoOfMkEqMk (F.map (nativeInfinityBoundaries E pq).arrow)
    (nativeInfinityBoundaries (F.mapSpectralSequence E) pq).arrow
    (by simpa only [Subobject.mapByFunctor, Subobject.mk_arrow] using
      nativeTargetInfinityBoundaries_subobject F E pq)

/-- The original mapped infinity cycle arrow is the comparison characteristic. -/
@[reassoc (attr := simp)]
theorem nativeTargetInfinityCyclesIso_arrow (E : SpectralSequence C c r₀) (pq : κ) :
    (nativeTargetInfinityCyclesIso F E pq).hom ≫
        (nativeInfinityCycles (F.mapSpectralSequence E) pq).arrow =
      F.map (nativeInfinityCycles E pq).arrow :=
  Subobject.ofMkLEMk_comp _

/-- The original mapped infinity boundary arrow is retained too. -/
@[reassoc (attr := simp)]
theorem nativeTargetInfinityBoundariesIso_arrow (E : SpectralSequence C c r₀) (pq : κ) :
    (nativeTargetInfinityBoundariesIso F E pq).hom ≫
        (nativeInfinityBoundaries (F.mapSpectralSequence E) pq).arrow =
      F.map (nativeInfinityBoundaries E pq).arrow :=
  Subobject.ofMkLEMk_comp _

/-- The two canonical infinity comparisons retain the original boundary inclusion. -/
@[reassoc]
theorem nativeTargetInfinityBoundarySquare (E : SpectralSequence C c r₀) (pq : κ) :
    F.map (nativeInfinityBoundaryInclusion E pq) ≫
        (nativeTargetInfinityCyclesIso F E pq).hom =
      (nativeTargetInfinityBoundariesIso F E pq).hom ≫
        nativeInfinityBoundaryInclusion (F.mapSpectralSequence E) pq := by
  apply (cancel_mono (nativeInfinityCycles (F.mapSpectralSequence E) pq).arrow).1
  simp only [Category.assoc, nativeTargetInfinityCyclesIso_arrow,
    nativeInfinityBoundaryInclusion, Subobject.ofLE_arrow, Subobject.ofLE_arrow_assoc,
    nativeTargetInfinityBoundariesIso_arrow, ← F.map_comp]

end CategoryTheory.SpectralSequence

