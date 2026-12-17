/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ShortComplex.RightHomologyCharacteristicMap
public import MathlibExt.Algebra.Homology.SpectralObject.NativeRightHomologyData
public import MathlibExt.Algebra.Homology.SpectralObject.RightEnlargementNaturality
public import MathlibExt.Algebra.Homology.SpectralObjectPageMap

/-! # Naturality of the native right homology data of spectral pages -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {C ι κ : Type*} [Category* C] [Abelian C] [Preorder ι]
  {c : ℤ → ComplexShape κ} {r₀ : ℤ} {X Y : SpectralObject C ι}
  (φ : X ⟶ Y) (data : SpectralSequenceDataCore ι c r₀)
  [X.HasSpectralSequence data] [Y.HasSpectralSequence data]

/-- The original right-enlarged E-map between the native opcycle objects. -/
def Hom.nativeSuccessorOpcyclesMap (r r' : ℤ) (pq : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    (nativeSuccessorRightHomologyData X data r r' pq hrr' hr).Q ⟶
      (nativeSuccessorRightHomologyData Y data r r' pq hrr' hr).Q :=
  Hom.EMap φ (homOfLE (data.le₀₁ r pq hr)) (homOfLE (data.le₁₂ pq))
    (homOfLE ((data.le₂₃ r pq hr).trans (data.i₃_le r r' pq hrr' hr)))
    (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) (by omega) (by rfl)

/-- The original E-map between the native homology objects at both enlarged endpoints. -/
def Hom.nativeSuccessorHomologyMap (r r' : ℤ) (pq : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    (nativeSuccessorRightHomologyData X data r r' pq hrr' hr).H ⟶
      (nativeSuccessorRightHomologyData Y data r r' pq hrr' hr).H :=
  Hom.EMap φ (homOfLE (data.le₀₁ r' pq (by omega))) (homOfLE (data.le₁₂ pq))
    (homOfLE (data.le₂₃ r' pq (by omega)))
    (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) (by omega) (by rfl)

/-- The actual page-map component preserves the original opcycle projection. -/
theorem Hom.nativeSuccessorOpcyclesMap_projection (r r' : ℤ) (pq : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    (nativeSuccessorRightHomologyData X data r r' pq hrr' hr).p ≫
        φ.nativeSuccessorOpcyclesMap data r r' pq hrr' hr =
      (φ.spectralSequencePageMap data r hr).f pq ≫
        (nativeSuccessorRightHomologyData Y data r r' pq hrr' hr).p := by
  simp only [nativeSuccessorRightHomologyData_projection, Hom.nativeSuccessorOpcyclesMap,
    Category.assoc]
  rw [Hom.rightEnlargement_naturality]
  simpa only [Hom.pageMapComponent, Category.assoc] using
    (congrArg
      (fun f => f ≫ Y.mapFourδ₄Toδ₃'
        (data.i₀ r pq hr) (data.i₁ pq) (data.i₂ pq)
        (data.i₃ r pq hr) (data.i₃ r' pq (by omega))
        (data.le₀₁ r pq hr) (data.le₁₂ pq) (data.le₂₃ r pq hr)
        (data.i₃_le r r' pq hrr' hr)
        (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) (by omega) (by rfl))
      (Hom.spectralSequencePageMap_f φ data r hr pq)).symm

/-- The original homology E-map preserves the native right homology inclusion. -/
theorem Hom.nativeSuccessorHomologyMap_inclusion (r r' : ℤ) (pq : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    φ.nativeSuccessorHomologyMap data r r' pq hrr' hr ≫
        (nativeSuccessorRightHomologyData Y data r r' pq hrr' hr).ι =
      (nativeSuccessorRightHomologyData X data r r' pq hrr' hr).ι ≫
        φ.nativeSuccessorOpcyclesMap data r r' pq hrr' hr := by
  simpa only [Hom.nativeSuccessorHomologyMap, Hom.nativeSuccessorOpcyclesMap,
    nativeSuccessorRightHomologyData_inclusion] using
    Hom.rightHomologyInclusion_naturality φ
      (data.i₀ r' pq (by omega)) (data.i₀ r pq hr) (data.i₁ pq)
      (data.i₂ pq) (data.i₃ r' pq (by omega))
      (data.i₀_le r r' pq hrr' hr) (data.le₀₁ r pq hr) (data.le₁₂ pq)
      ((data.le₂₃ r pq hr).trans (data.i₃_le r r' pq hrr' hr))
      (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) (by omega) (by rfl)

/-- The native successor E-maps form right homology map data for the actual fixed-page map. -/
def Hom.nativeSuccessorRightHomologyMapData (r r' : ℤ) (pq : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    ShortComplex.RightHomologyMapData
      ((HomologicalComplex.shortComplexFunctor C (c r) pq).map
        (φ.spectralSequencePageMap data r hr))
      (nativeSuccessorRightHomologyData X data r r' pq hrr' hr)
      (nativeSuccessorRightHomologyData Y data r r' pq hrr' hr) :=
  ShortComplex.RightHomologyMapData.ofCharacteristics _ _ _
    (φ.nativeSuccessorOpcyclesMap data r r' pq hrr' hr)
    (φ.nativeSuccessorHomologyMap data r r' pq hrr' hr)
    (φ.nativeSuccessorOpcyclesMap_projection data r r' pq hrr' hr)
    (φ.nativeSuccessorHomologyMap_inclusion data r r' pq hrr' hr)

/-- The actual homology map reads the original E-map at the two successor endpoints. -/
theorem Hom.nativeSuccessorRightHomologyMap_comm (r r' : ℤ) (pq : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    HomologicalComplex.homologyMap (φ.spectralSequencePageMap data r hr) pq ≫
        (nativeSuccessorRightHomologyData Y data r r' pq hrr' hr).homologyIso.hom =
      (nativeSuccessorRightHomologyData X data r r' pq hrr' hr).homologyIso.hom ≫
        φ.nativeSuccessorHomologyMap data r r' pq hrr' hr :=
  (φ.nativeSuccessorRightHomologyMapData data r r' pq hrr' hr).homologyMap_comm

/-- The next-page map reads the same E-map as the native successor homology map. -/
theorem Hom.nativeSuccessorRightPageXIso_naturality (r r' : ℤ) (pq : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    (φ.spectralSequencePageMap data r' (by omega)).f pq ≫
        (nativeSuccessorRightPageXIso Y data r r' pq hrr' hr).hom =
      (nativeSuccessorRightPageXIso X data r r' pq hrr' hr).hom ≫
        φ.nativeSuccessorHomologyMap data r r' pq hrr' hr := by
  simpa only [nativeSuccessorRightPageXIso, Hom.nativeSuccessorHomologyMap,
    Hom.pageMapComponent] using
    Hom.spectralSequencePageMap_f φ data r' (by omega) pq

end CategoryTheory.Abelian.SpectralObject
