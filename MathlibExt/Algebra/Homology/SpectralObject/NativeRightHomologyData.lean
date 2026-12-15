/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-! # The original native right homology data of successive spectral pages -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {C ι κ : Type*} [Category* C] [Abelian C] [Preorder ι]
  {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (X : SpectralObject C ι) (data : SpectralSequenceDataCore ι c r₀)
  [X.HasSpectralSequence data]

/-- The native homology data is evaluated at the original predecessor, position and successor,
with its original six recipe endpoints. -/
def nativeSuccessorRightHomologyData (r r' : ℤ) (pq : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    (((X.spectralSequence data).page r hr).sc pq).RightHomologyData :=
  (X.spectralSequenceHomologyData data r r' hrr' hr
    ((c r).prev pq) pq ((c r).next pq) rfl rfl
    (data.i₀ r' pq (by omega)) (data.i₀ r pq hr) (data.i₁ pq) (data.i₂ pq)
    (data.i₃ r pq hr) (data.i₃ r' pq (by omega))
    rfl rfl rfl rfl rfl rfl
    (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) rfl (by omega) (by rfl)).right

unseal spectralSequence in
/-- The native opcycle projection is the actual right-enlarging page map. -/
theorem nativeSuccessorRightHomologyData_projection (r r' : ℤ) (pq : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    (nativeSuccessorRightHomologyData X data r r' pq hrr' hr).p =
      (X.spectralSequencePageXIso data r hr pq
        (data.i₀ r pq hr) (data.i₁ pq) (data.i₂ pq) (data.i₃ r pq hr)
        rfl rfl rfl rfl (data.deg pq - 1) (data.deg pq) (data.deg pq + 1)
        rfl (by omega) (by rfl)).hom ≫
      X.mapFourδ₄Toδ₃' (data.i₀ r pq hr) (data.i₁ pq) (data.i₂ pq)
        (data.i₃ r pq hr) (data.i₃ r' pq (by omega))
        (data.le₀₁ r pq hr) (data.le₁₂ pq) (data.le₂₃ r pq hr)
        (data.i₃_le r r' pq hrr' hr)
        (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) (by omega) (by rfl) := rfl

unseal spectralSequence in
/-- The native right homology inclusion is the actual left-enlarging map at the
right-enlarged endpoint, as supplied by native epi-mono factorization. -/
theorem nativeSuccessorRightHomologyData_inclusion (r r' : ℤ) (pq : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    (nativeSuccessorRightHomologyData X data r r' pq hrr' hr).ι =
      X.mapFourδ₁Toδ₀' (data.i₀ r' pq (by omega)) (data.i₀ r pq hr)
        (data.i₁ pq) (data.i₂ pq) (data.i₃ r' pq (by omega))
        (data.i₀_le r r' pq hrr' hr) (data.le₀₁ r pq hr) (data.le₁₂ pq)
        (data.le₂₃ r' pq (by omega))
        (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) (by omega) (by rfl) := rfl

/-- The next native page reads the original homology object in the right homology data. -/
def nativeSuccessorRightPageXIso (r r' : ℤ) (pq : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    ((X.spectralSequence data).page r' (by omega)).X pq ≅
      (nativeSuccessorRightHomologyData X data r r' pq hrr' hr).H :=
  X.spectralSequencePageXIso data r' (by omega) pq
    (data.i₀ r' pq (by omega)) (data.i₁ pq) (data.i₂ pq) (data.i₃ r' pq (by omega))
    rfl rfl rfl rfl (data.deg pq - 1) (data.deg pq) (data.deg pq + 1)
    rfl (by omega) (by rfl)

unseal spectralSequence in
/-- The actual native successor isomorphism is the right homology-data isomorphism
followed by the inverse of the original next-page chart. -/
theorem nativeSuccessorRightHomologyData_iso (r r' : ℤ) (pq : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    (X.spectralSequence data).iso r r' pq hrr' hr =
      (nativeSuccessorRightHomologyData X data r r' pq hrr' hr).homologyIso ≪≫
        (nativeSuccessorRightPageXIso X data r r' pq hrr' hr).symm := by
  rw [nativeSuccessorRightHomologyData,
    spectralSequenceHomologyData_right_homologyIso_eq_left_homologyIso]
  simpa only [nativeSuccessorRightPageXIso, HomologicalComplex.homologyIsoSc'_eq_refl,
    Iso.refl_trans] using
    X.spectralSequence_iso data r r' hrr' hr ((c r).prev pq) pq ((c r).next pq) rfl rfl
      (data.i₀ r' pq (by omega)) (data.i₀ r pq hr) (data.i₁ pq) (data.i₂ pq)
      (data.i₃ r pq hr) (data.i₃ r' pq (by omega)) rfl rfl rfl rfl rfl rfl
      (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) rfl (by omega) (by rfl)

end CategoryTheory.Abelian.SpectralObject
