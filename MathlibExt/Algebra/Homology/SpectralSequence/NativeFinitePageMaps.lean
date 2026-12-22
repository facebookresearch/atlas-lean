/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeFinitePageQuotient
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeStageMaps
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Abelian.Exact

/-! # Original native morphisms on finite cycle/boundary quotient pages -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {E F G : SpectralSequence C c r₀}

/-- The original finite-stage cycle and boundary maps preserve their actual inclusion. -/
theorem nativeFiniteBoundarySquare (φ : E ⟶ F) (pq : κ) (k : ℕ) :
    nativeBoundaryInclusion E pq k ≫ nativeCyclesMap φ pq k =
      nativeBoundariesMap φ pq k ≫ nativeBoundaryInclusion F pq k := by
  apply (cancel_mono (nativeCycles F pq k).arrow).1
  simp only [Category.assoc, nativeCyclesMap_arrow, nativeBoundariesMap_arrow,
    nativeBoundaryInclusion_arrow, nativeBoundaryInclusion_arrow_assoc]

/-- The actual native finite quotient map is the original boundary/cycle cokernel map. -/
def nativeStageQuotientMap (φ : E ⟶ F) (pq : κ) (k : ℕ) :
    nativeStageQuotient E pq k ⟶ nativeStageQuotient F pq k :=
  cokernel.map (nativeBoundaryInclusion E pq k) (nativeBoundaryInclusion F pq k)
    (nativeBoundariesMap φ pq k) (nativeCyclesMap φ pq k) (nativeFiniteBoundarySquare φ pq k)

@[reassoc (attr := simp)]
theorem nativeStageQuotientMap_π (φ : E ⟶ F) (pq : κ) (k : ℕ) :
    cokernel.π (nativeBoundaryInclusion E pq k) ≫ nativeStageQuotientMap φ pq k =
      nativeCyclesMap φ pq k ≫ cokernel.π (nativeBoundaryInclusion F pq k) :=
  cokernel.π_desc _ _ _

/-- The actual finite cycle projection preserves every original native page-map component. -/
@[reassoc (attr := simp)]
theorem nativeFinitePageProjection_naturality (φ : E ⟶ F) (pq : κ) (k : ℕ) :
    nativeCyclesMap φ pq k ≫ nativeFinitePageProjection F pq k =
      nativeFinitePageProjection E pq k ≫ (φ.hom (r₀ + (k : ℤ)) (by omega)).f pq := by
  simp only [nativeCyclesMap, nativeFinitePageProjection, Category.assoc,
    Iso.inv_hom_id_assoc, nativeStageMap_projection]

@[reassoc (attr := simp)]
theorem nativeBoundaryInclusion_projection (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeBoundaryInclusion E pq k ≫ nativeFinitePageProjection E pq k = 0 := by
  rw [nativeFinitePageProjection, ← Category.assoc, nativeBoundaryInclusion_underlyingIso,
    Category.assoc, kernel.condition, comp_zero]

/-- The actual finite-page projection has its original boundary inclusion as kernel. -/
def nativeFinitePageKernelSequence (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    ShortComplex C :=
  ShortComplex.mk _ _ (nativeBoundaryInclusion_projection E pq k)

/-- The original finite cycle/boundary/page row is short exact by the earned native quotient iso. -/
theorem nativeFinitePageKernelSequence_shortExact
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    (nativeFinitePageKernelSequence E pq k).ShortExact := by
  let e : ShortComplex.cokernelSequence (nativeBoundaryInclusion E pq k) ≅
      nativeFinitePageKernelSequence E pq k :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (nativeStageQuotientPageIso E pq k)
      (by simp) (by simpa only [Category.id_comp] using (nativeStageQuotientPageIso_π E pq k).symm)
  exact
    { exact := ShortComplex.exact_of_iso e (ShortComplex.cokernelSequence_exact _)
      mono_f := by change Mono (Subobject.ofLE _ _ _); infer_instance
      epi_g := nativeFinitePageProjection_epi E pq k }

/-- The actual finite projection kernel is the original finite boundary subobject in its cycle
stage. -/
theorem nativeFinitePageProjection_kernelSubobject
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    kernelSubobject (nativeFinitePageProjection E pq k) =
      Subobject.mk (nativeBoundaryInclusion E pq k) := by
  have h := (ShortComplex.exact_iff_image_eq_kernel (nativeFinitePageKernelSequence E pq k)).1
    (nativeFinitePageKernelSequence_shortExact E pq k).exact
  simpa only [imageSubobject_mono] using h.symm

/-- The original quotient-page identification is natural for the actual native
spectral-sequence maps. -/
@[reassoc]
theorem nativeStageQuotientPageIso_naturality (φ : E ⟶ F) (pq : κ) (k : ℕ) :
    nativeStageQuotientMap φ pq k ≫ (nativeStageQuotientPageIso F pq k).hom =
      (nativeStageQuotientPageIso E pq k).hom ≫
        (φ.hom (r₀ + (k : ℤ)) (by omega)).f pq := by
  apply (cancel_epi (cokernel.π (nativeBoundaryInclusion E pq k))).1
  simp only [Category.assoc, nativeStageQuotientMap_π_assoc, nativeStageQuotientMap_π,
    nativeStageQuotientPageIso_π, nativeStageQuotientPageIso_π_assoc,
    nativeFinitePageProjection_naturality]

end CategoryTheory.SpectralSequence
