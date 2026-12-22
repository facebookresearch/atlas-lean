/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeCycleBoundaryStages

/-! # Finite native spectral pages as their original cycle/boundary quotients -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The original finite boundary-to-cycle inclusion. -/
def nativeBoundaryInclusion (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    (nativeBoundaries E pq k : C) ⟶ (nativeCycles E pq k : C) :=
  Subobject.ofLE _ _ (nativeBoundaries_le_cycles E pq k)

@[reassoc (attr := simp)]
theorem nativeBoundaryInclusion_arrow (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeBoundaryInclusion E pq k ≫ (nativeCycles E pq k).arrow =
      (nativeBoundaries E pq k).arrow := Subobject.ofLE_arrow _

/-- The original finite-page quotient is the actual cokernel of its boundary inclusion. -/
def nativeStageQuotient (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) : C :=
  cokernel (nativeBoundaryInclusion E pq k)

/-- The original finite-page projection is read through the actual cycle representative. -/
def nativeFinitePageProjection (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    (nativeCycles E pq k : C) ⟶ (E.page (r₀ + (k : ℤ)) (by omega)).X pq :=
  (Subobject.underlyingIso (nativeStage E pq k).inclusion).hom ≫
    (nativeStage E pq k).projection

instance nativeFinitePageProjection_epi (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    Epi (nativeFinitePageProjection E pq k) := by
  dsimp [nativeFinitePageProjection]
  infer_instance

/-- The finite boundary inclusion is the original kernel inclusion in the
actual cycle representative, through the canonical subobject presentations. -/
theorem nativeBoundaryInclusion_underlyingIso
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeBoundaryInclusion E pq k ≫
        (Subobject.underlyingIso (nativeStage E pq k).inclusion).hom =
      (Subobject.underlyingIso
        (kernel.ι (nativeStage E pq k).projection ≫ (nativeStage E pq k).inclusion)).hom ≫
          kernel.ι (nativeStage E pq k).projection := by
  apply (cancel_mono (nativeStage E pq k).inclusion).1
  calc
    _ = nativeBoundaryInclusion E pq k ≫ (nativeCycles E pq k).arrow := by
      rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
    _ = (nativeBoundaries E pq k).arrow := nativeBoundaryInclusion_arrow E pq k
    _ = _ := by
      simp only [Category.assoc, nativeBoundaries, Subobject.underlyingIso_hom_comp_eq_mk]

/-- The original finite quotient identifies with the native coimage of its actual stage
projection. -/
def nativeStageQuotientCoimageIso (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeStageQuotient E pq k ≅ Abelian.coimage (nativeStage E pq k).projection :=
  cokernel.mapIso (nativeBoundaryInclusion E pq k)
    (kernel.ι (nativeStage E pq k).projection)
    (Subobject.underlyingIso
      (kernel.ι (nativeStage E pq k).projection ≫ (nativeStage E pq k).inclusion))
    (Subobject.underlyingIso (nativeStage E pq k).inclusion)
    (nativeBoundaryInclusion_underlyingIso E pq k)

@[reassoc (attr := simp)]
theorem nativeStageQuotientCoimageIso_π
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    cokernel.π (nativeBoundaryInclusion E pq k) ≫
        (nativeStageQuotientCoimageIso E pq k).hom =
      (Subobject.underlyingIso (nativeStage E pq k).inclusion).hom ≫
        Abelian.coimage.π (nativeStage E pq k).projection := by
  exact cokernel.π_desc _ _ _

/-- The actual native finite page is the quotient of its original cycles by its
original boundaries, since its stage projection is epic. -/
def nativeStageQuotientPageIso (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeStageQuotient E pq k ≅ (E.page (r₀ + (k : ℤ)) (by omega)).X pq :=
  nativeStageQuotientCoimageIso E pq k ≪≫
    asIso (Abelian.factorThruCoimage (nativeStage E pq k).projection)

@[reassoc (attr := simp)]
theorem nativeStageQuotientPageIso_π (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    cokernel.π (nativeBoundaryInclusion E pq k) ≫ (nativeStageQuotientPageIso E pq k).hom =
      nativeFinitePageProjection E pq k := by
  change cokernel.π (nativeBoundaryInclusion E pq k) ≫
      ((nativeStageQuotientCoimageIso E pq k).hom ≫
        Abelian.factorThruCoimage (nativeStage E pq k).projection) = _
  rw [← Category.assoc, nativeStageQuotientCoimageIso_π, Category.assoc]
  exact congrArg (fun f => (Subobject.underlyingIso (nativeStage E pq k).inclusion).hom ≫ f)
    (cokernel.π_desc _ _ _)

end CategoryTheory.SpectralSequence
