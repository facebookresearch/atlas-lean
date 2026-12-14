/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailCommonBoundary

/-!
# Finite-quotient detection of the first-layer connecting map

The quotient of two consecutive tails maps to each finite interval
through the cokernel-composition sequence. Naturality of its
homology connecting map identifies the finite obstruction with the
full connecting map followed by the finite quotient projection.
Exactness identifies the finite-to-layer homology image with that kernel.

The product of these projections detects their simultaneous vanishing.
This is a statement about all finite quotient maps; it makes no assertion
that separately chosen finite lifts form a compatible infinite family.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]

/-- The short exact quotient sequence for an arbitrary finite width. -/
abbrev finiteLayerSequence (p : ℤ) (r : ℕ) : ShortComplex (CochainComplex D ℤ) :=
  cokernelCompShortComplex
    (K.dualResolutionTailMap (p + 1) ((p + 1) + 1 + (r : ℤ)) (by omega))
    (K.dualResolutionTailMap p (p + 1) (by omega))

theorem finiteLayerSequence_shortExact (p : ℤ) (r : ℕ) :
    (finiteLayerSequence K p r).ShortExact :=
  cokernelCompShortComplex_shortExact _ _

/-- The middle finite quotient is the quotient by the direct
tail map; the comparison is induced by the composition equation. -/
def finiteLayerComplexIso (p : ℤ) (r : ℕ) :
    (finiteLayerSequence K p r).X₂ ≅
      cokernel (K.dualResolutionTailMap p ((p + 1) + 1 + (r : ℤ)) (by omega)) :=
  cokernelIsoOfEq (by exact K.dualResolutionTailMap_comp p (p + 1)
    ((p + 1) + 1 + (r : ℤ)) (by omega) (by omega))

@[reassoc (attr := simp)]
theorem finiteLayerComplexIso_π (p : ℤ) (r : ℕ) :
    cokernel.π
        (K.dualResolutionTailMap (p + 1) ((p + 1) + 1 + (r : ℤ)) (by omega) ≫
          K.dualResolutionTailMap p (p + 1) (by omega)) ≫
      (finiteLayerComplexIso K p r).hom =
        cokernel.π (K.dualResolutionTailMap p ((p + 1) + 1 + (r : ℤ)) (by omega)) :=
  π_comp_cokernelIsoOfEq_hom _

/-- The full adjacent-tail sequence maps to the finite quotient
sequence through its two quotient projections. -/
def layerSequenceToFinite (p : ℤ) (r : ℕ) :
    layerSequence K p ⟶ finiteLayerSequence K p r where
  τ₁ := cokernel.π
    (K.dualResolutionTailMap (p + 1) ((p + 1) + 1 + (r : ℤ)) (by omega))
  τ₂ := cokernel.π
    (K.dualResolutionTailMap (p + 1) ((p + 1) + 1 + (r : ℤ)) (by omega) ≫
      K.dualResolutionTailMap p (p + 1) (by omega))
  τ₃ := 𝟙 _
  comm₁₂ := by
    dsimp [layerSequence, ShortComplex.cokernelSequence, finiteLayerSequence,
      cokernelCompShortComplex, kernelCokernelCompSequence]
    simp only [cokernel.map, cokernel.π_desc]
  comm₂₃ := by
    dsimp [layerSequence, ShortComplex.cokernelSequence, finiteLayerSequence,
      cokernelCompShortComplex, kernelCokernelCompSequence]
    simp only [cokernel.map, cokernel.π_desc, Category.id_comp, Category.comp_id]

/-- The finite connecting map retains the first-layer object. -/
def finiteLayerConnecting (p : ℤ) (r : ℕ) (n : ℤ) :
    (layer K p).homology n ⟶ ((finiteLayerSequence K p r).X₁).homology (n + 1) :=
  (finiteLayerSequence_shortExact K p r).δ n (n + 1)
    (by change n + 1 = n + 1; rfl)

/-- Native connecting-map naturality preserves the full-to-finite projection. -/
@[reassoc]
theorem connecting_projection (p : ℤ) (r : ℕ) (n : ℤ) :
    connecting K p n ≫ homologyMap
        (cokernel.π
          (K.dualResolutionTailMap (p + 1) ((p + 1) + 1 + (r : ℤ)) (by omega)))
        (n + 1) = finiteLayerConnecting K p r n := by
  simpa only [layerSequenceToFinite, homologyMap_id, Category.id_comp] using
    HomologicalComplex.HomologySequence.δ_naturality
      (layerSequenceToFinite K p r) (layerSequence_shortExact K p)
      (finiteLayerSequence_shortExact K p r) n (n + 1)
      (by change n + 1 = n + 1; rfl)

/-- The finite-to-first-layer homology image is the kernel of
the full connecting map followed by that finite next-tail projection. -/
theorem finiteLayerImage_eq_kernel (p : ℤ) (r : ℕ) (n : ℤ) :
    imageSubobject (homologyMap (finiteLayerSequence K p r).g n) =
      kernelSubobject (connecting K p n ≫ homologyMap
        (cokernel.π
          (K.dualResolutionTailMap (p + 1) ((p + 1) + 1 + (r : ℤ)) (by omega)))
        (n + 1)) := by
  rw [connecting_projection]
  exact (ShortComplex.exact_iff_image_eq_kernel _).1
    ((finiteLayerSequence_shortExact K p r).homology_exact₃ n (n + 1)
      (by change n + 1 = n + 1; rfl))

section ProductDetection

variable [HasCountableProducts D]

/-- The simultaneous finite connecting equations are precisely the
kernel equation for the product of quotient-homology projections. -/
theorem inverseConnecting_comp_eq_zero_iff {W : D} (p n : ℤ)
    (x : W ⟶ (layer K p).homology n) :
    x ≫ inverseConnecting K p n = 0 ↔
      ∀ r : ℕ, x ≫ finiteLayerConnecting K p r n = 0 := by
  constructor
  · intro hx r
    have h := congrArg
      (fun a => a ≫ Pi.π
        (fun s : ℕ => (finiteQuotient K (p + 1) s).homology (n + 1)) r) hx
    simpa only [inverseConnecting, Category.assoc, finiteComparison_π,
      connecting_projection, zero_comp] using h
  · intro h
    apply Pi.hom_ext
    intro r
    simpa only [inverseConnecting, Category.assoc, finiteComparison_π,
      connecting_projection, zero_comp] using h r

end ProductDetection

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
