/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTail
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCompositeBoundaryQuotient
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public meta import Lean.Elab.Tactic.Omega

/-!
# Common boundaries and homology grades of the resolution-product tails

The adjacent-tail quotient and the quotient of the chosen total by a tail
give two homology sequences. The incoming boundary from the latter,
followed by the first-layer cycle projection, is a map to the kernel of
the former's connecting morphism. Quotienting by this common boundary
receives a canonical map from the decreasing homology-image grade of
the chosen total.

The full tail also maps to the product of the homology groups of its
finite quotients. The common-boundary kernel-composition sequence
therefore compares the true connecting kernel with the kernel detected
by all these quotient projections. Its connecting image is retained.
No infinity-page identification or vanishing of that image is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]

/-- The adjacent quotient of the resolution-product tails. -/
abbrev layer (p : ℤ) : CochainComplex D ℤ :=
  cokernel (K.dualResolutionTailMap p (p + 1) (by omega))

/-- The adjacent-tail short complex uses the quotient projection. -/
abbrev layerSequence (p : ℤ) : ShortComplex (CochainComplex D ℤ) :=
  ShortComplex.cokernelSequence (K.dualResolutionTailMap p (p + 1) (by omega))

theorem layerSequence_shortExact (p : ℤ) : (layerSequence K p).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := by infer_instance
  epi_g := by infer_instance

/-- The prefix quotient of the chosen full total. -/
abbrev prefix (p : ℤ) : CochainComplex D ℤ :=
  cokernel (K.dualResolutionTailInclusion p)

abbrev prefixSequence (p : ℤ) : ShortComplex (CochainComplex D ℤ) :=
  ShortComplex.cokernelSequence (K.dualResolutionTailInclusion p)

theorem prefixSequence_shortExact (p : ℤ) : (prefixSequence K p).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := by infer_instance
  epi_g := by infer_instance

/-- The first-layer connecting homomorphism, in total degree `n`. -/
def connecting (p n : ℤ) : (layer K p).homology n ⟶
    (K.dualResolutionTail (p + 1)).homology (n + 1) :=
  (layerSequence_shortExact K p).δ n (n + 1) (by change n + 1 = n + 1; rfl)

/-- The projection from tail homology to first-layer cycles. -/
def cycleProjection (p n : ℤ) : (K.dualResolutionTail p).homology n ⟶
    kernel (connecting K p n) :=
  kernel.lift (connecting K p n)
    (homologyMap (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n)
    (by exact (layerSequence_shortExact K p).comp_δ n (n + 1)
      (by change n + 1 = n + 1; rfl))

@[reassoc (attr := simp)]
theorem cycleProjection_ι (p n : ℤ) :
    cycleProjection K p n ≫ kernel.ι (connecting K p n) =
      homologyMap (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n :=
  kernel.lift_ι _ _ _

instance cycleProjection_epi (p n : ℤ) : Epi (cycleProjection K p n) := by
  exact ((layerSequence_shortExact K p).homology_exact₃ n (n + 1)
    (by change n + 1 = n + 1; rfl)).epi_kernelLift

@[reassoc]
theorem tailMap_cycleProjection_zero (p n : ℤ) :
    homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n ≫
      cycleProjection K p n = 0 := by
  apply (cancel_mono (kernel.ι (connecting K p n))).1
  rw [Category.assoc, cycleProjection_ι, zero_comp, ← homologyMap_comp,
    cokernel.condition, homologyMap_zero]

/-- The incoming prefix boundary in the homology of the tail. -/
def prefixBoundary (p n : ℤ) : (prefix K p).homology (n - 1) ⟶
    (K.dualResolutionTail p).homology n :=
  (prefixSequence_shortExact K p).δ (n - 1) n
    (by change n - 1 + 1 = n; omega)

/-- The same incoming boundary, projected to the first-layer connecting kernel. -/
def incomingBoundary (p n : ℤ) : (prefix K p).homology (n - 1) ⟶
    kernel (connecting K p n) :=
  prefixBoundary K p n ≫ cycleProjection K p n

@[reassoc]
theorem incomingBoundary_ι (p n : ℤ) :
    incomingBoundary K p n ≫ kernel.ι (connecting K p n) =
      prefixBoundary K p n ≫
        homologyMap (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n := by
  rw [incomingBoundary, Category.assoc, cycleProjection_ι]

/-- The common-boundary quotient of first-layer cycles. -/
abbrev cyclesQuotient (p n : ℤ) : D := cokernel (incomingBoundary K p n)

/-- The tail homology map into full-total homology. -/
abbrev toTotal (p n : ℤ) : (K.dualResolutionTail p).homology n ⟶
    K.dualResolutionTotal.homology n :=
  homologyMap (K.dualResolutionTailInclusion p) n

@[reassoc]
theorem tailMap_toTotal (p n : ℤ) :
    homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n ≫
      toTotal K p n = toTotal K (p + 1) n := by
  rw [toTotal, toTotal, ← homologyMap_comp, dualResolutionTailMap_inclusion]

/-- The decreasing filtration piece is the image of the tail homology. -/
abbrev imagePiece (p n : ℤ) : D := image (toTotal K p n)

/-- The map between consecutive homology images. -/
def imageStep (p n : ℤ) : imagePiece K (p + 1) n ⟶ imagePiece K p n :=
  (image.eqToIso (tailMap_toTotal K p n)).inv ≫
    image.preComp (homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n)
      (toTotal K p n)

@[reassoc (attr := simp)]
theorem imageStep_ι (p n : ℤ) :
    imageStep K p n ≫ image.ι (toTotal K p n) = image.ι (toTotal K (p + 1) n) := by
  dsimp only [imageStep]
  rw [Category.assoc, image.preComp_ι, image.eq_fac (tailMap_toTotal K p n),
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

instance imageStep_mono (p n : ℤ) : Mono (imageStep K p n) :=
  mono_of_mono_fac (imageStep_ι K p n)

@[reassoc]
theorem imageStep_cover (p n : ℤ) :
    homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n ≫
        factorThruImage (toTotal K p n) =
      factorThruImage (toTotal K (p + 1) n) ≫ imageStep K p n := by
  apply (cancel_mono (image.ι (toTotal K p n))).1
  simp only [Category.assoc, image.fac, imageStep_ι]
  exact tailMap_toTotal K p n

/-- The homology-image grade of the chosen full total. -/
abbrev grade (p n : ℤ) : D := cokernel (imageStep K p n)

/-- The prefix long exact sequence descends the cycle quotient through
the image in the full-total homology. -/
def imageToCyclesQuotient (p n : ℤ) : imagePiece K p n ⟶ cyclesQuotient K p n := by
  let h := (prefixSequence_shortExact K p).homology_exact₁ (n - 1) n
    (by change n - 1 + 1 = n; omega)
  exact h.isColimitImage.desc (CokernelCofork.ofπ
    (cycleProjection K p n ≫ cokernel.π (incomingBoundary K p n))
    (by simpa only [incomingBoundary, Category.assoc] using
      cokernel.condition (incomingBoundary K p n)))

@[reassoc (attr := simp)]
theorem imageToCyclesQuotient_cover (p n : ℤ) :
    factorThruImage (toTotal K p n) ≫ imageToCyclesQuotient K p n =
      cycleProjection K p n ≫ cokernel.π (incomingBoundary K p n) :=
  Cofork.IsColimit.π_desc _

instance imageToCyclesQuotient_epi (p n : ℤ) : Epi (imageToCyclesQuotient K p n) := by
  letI : Epi (cycleProjection K p n ≫ cokernel.π (incomingBoundary K p n)) :=
    inferInstance
  exact epi_of_epi_fac (imageToCyclesQuotient_cover K p n)

@[reassoc]
theorem imageStep_imageToCyclesQuotient_zero (p n : ℤ) :
    imageStep K p n ≫ imageToCyclesQuotient K p n = 0 := by
  apply (cancel_epi (factorThruImage (toTotal K (p + 1) n))).1
  calc
    factorThruImage (toTotal K (p + 1) n) ≫
        (imageStep K p n ≫ imageToCyclesQuotient K p n) =
        (homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n ≫
          factorThruImage (toTotal K p n)) ≫ imageToCyclesQuotient K p n := by
      rw [← Category.assoc, ← imageStep_cover]
    _ = homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n ≫
        (cycleProjection K p n ≫ cokernel.π (incomingBoundary K p n)) := by
      rw [Category.assoc, imageToCyclesQuotient_cover]
    _ = 0 := by rw [← Category.assoc, tailMap_cycleProjection_zero, zero_comp]
    _ = factorThruImage (toTotal K (p + 1) n) ≫ 0 := by rw [comp_zero]

/-- The full-total homology grade maps to the common-boundary quotient. -/
def gradeToCyclesQuotient (p n : ℤ) : grade K p n ⟶ cyclesQuotient K p n :=
  cokernel.desc (imageStep K p n) (imageToCyclesQuotient K p n)
    (by exact imageStep_imageToCyclesQuotient_zero K p n)

@[reassoc (attr := simp)]
theorem gradeToCyclesQuotient_π (p n : ℤ) :
    cokernel.π (imageStep K p n) ≫ gradeToCyclesQuotient K p n =
      imageToCyclesQuotient K p n :=
  cokernel.π_desc _ _ _

instance gradeToCyclesQuotient_epi (p n : ℤ) : Epi (gradeToCyclesQuotient K p n) :=
  epi_of_epi_fac (gradeToCyclesQuotient_π K p n)

section Naturality

variable (K' : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ))
  [K'.HasTotal (.down ℤ)] (p n : ℤ)

/-- Native homology naturality transports the first-layer cycle projection. -/
@[reassoc]
theorem cycleProjection_naturality
    (ψ : layerSequence K p ⟶ layerSequence K' p) :
    cycleProjection K p n ≫
        kernel.map (connecting K p n) (connecting K' p n)
          (homologyMap ψ.τ₃ n) (homologyMap ψ.τ₁ (n + 1))
          (by exact HomologicalComplex.HomologySequence.δ_naturality ψ
            (layerSequence_shortExact K p) (layerSequence_shortExact K' p)
            n (n + 1) (by change n + 1 = n + 1; rfl)) =
      homologyMap ψ.τ₂ n ≫ cycleProjection K' p n := by
  apply (cancel_mono (kernel.ι (connecting K' p n))).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
    cycleProjection_ι, cycleProjection_ι_assoc]
  simpa only [homologyMap_comp] using
    congrArg (fun a => homologyMap a n) ψ.comm₂₃.symm

/-- Maps of the two quotient sequences preserve their common
boundary whenever they agree on the shared tail complex. -/
@[reassoc]
theorem incomingBoundary_naturality
    (φ : prefixSequence K p ⟶ prefixSequence K' p)
    (ψ : layerSequence K p ⟶ layerSequence K' p) (h : φ.τ₁ = ψ.τ₂) :
    incomingBoundary K p n ≫
        kernel.map (connecting K p n) (connecting K' p n)
          (homologyMap ψ.τ₃ n) (homologyMap ψ.τ₁ (n + 1))
          (by exact HomologicalComplex.HomologySequence.δ_naturality ψ
            (layerSequence_shortExact K p) (layerSequence_shortExact K' p)
            n (n + 1) (by change n + 1 = n + 1; rfl)) =
      homologyMap φ.τ₃ (n - 1) ≫ incomingBoundary K' p n := by
  have hb : prefixBoundary K p n ≫ homologyMap φ.τ₁ n =
      homologyMap φ.τ₃ (n - 1) ≫ prefixBoundary K' p n :=
    HomologicalComplex.HomologySequence.δ_naturality φ
      (prefixSequence_shortExact K p) (prefixSequence_shortExact K' p)
      (n - 1) n (by change n - 1 + 1 = n; omega)
  dsimp only [incomingBoundary]
  rw [Category.assoc, cycleProjection_naturality, ← Category.assoc, ← h, hb,
    Category.assoc]

end Naturality

section FiniteQuotientDetection

variable [HasCountableProducts D]

/-- Each finite quotient uses the tail map and its quotient projection. -/
abbrev finiteQuotient (p : ℤ) (r : ℕ) : CochainComplex D ℤ :=
  cokernel (K.dualResolutionTailMap p (p + 1 + (r : ℤ)) (by omega))

/-- The homology map to the product of all finite-quotient homologies. -/
def finiteComparison (p n : ℤ) : (K.dualResolutionTail p).homology n ⟶
    ∏ᶜ (fun r : ℕ => (finiteQuotient K p r).homology n) :=
  Pi.lift (fun r => homologyMap
    (cokernel.π (K.dualResolutionTailMap p (p + 1 + (r : ℤ)) (by omega))) n)

@[reassoc (attr := simp)]
theorem finiteComparison_π (p n : ℤ) (r : ℕ) :
    finiteComparison K p n ≫ Pi.π (fun s : ℕ => (finiteQuotient K p s).homology n) r =
      homologyMap
        (cokernel.π (K.dualResolutionTailMap p (p + 1 + (r : ℤ)) (by omega))) n :=
  Pi.lift_comp_π _ _

/-- The first-layer connecting map detected by every finite next-tail quotient. -/
abbrev inverseConnecting (p n : ℤ) :=
  connecting K p n ≫ finiteComparison K (p + 1) (n + 1)

/-- The common-boundary sequence compares the full connecting kernel
with the kernel detected by all finite quotient projections. -/
abbrev commonBoundarySequence (p n : ℤ) : ShortComplex D :=
  CategoryTheory.KernelCompositeBoundaryQuotient.sequence
    (connecting K p n) (finiteComparison K (p + 1) (n + 1)) (incomingBoundary K p n)

theorem commonBoundarySequence_shortExact (p n : ℤ) :
    (commonBoundarySequence K p n).ShortExact :=
  CategoryTheory.KernelCompositeBoundaryQuotient.sequence_shortExact _ _ _

/-- The concrete comparison from the full-total homology grade. -/
def gradeToFiniteDetectedQuotient (p n : ℤ) :
    grade K p n ⟶ (commonBoundarySequence K p n).X₂ :=
  gradeToCyclesQuotient K p n ≫ (commonBoundarySequence K p n).f

@[reassoc]
theorem gradeToFiniteDetectedQuotient_cover (p n : ℤ) :
    factorThruImage (toTotal K p n) ≫ cokernel.π (imageStep K p n) ≫
        gradeToFiniteDetectedQuotient K p n =
      cycleProjection K p n ≫
        CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
          (connecting K p n) (finiteComparison K (p + 1) (n + 1)) ≫
        cokernel.π (incomingBoundary K p n ≫
          CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
            (connecting K p n) (finiteComparison K (p + 1) (n + 1))) := by
  calc
    _ = factorThruImage (toTotal K p n) ≫
        (imageToCyclesQuotient K p n ≫ (commonBoundarySequence K p n).f) := by
      simp only [gradeToFiniteDetectedQuotient, Category.assoc,
        gradeToCyclesQuotient_π_assoc]
    _ = cycleProjection K p n ≫
        (cokernel.π (incomingBoundary K p n) ≫ (commonBoundarySequence K p n).f) := by
      rw [← Category.assoc, imageToCyclesQuotient_cover, Category.assoc]
    _ = _ := by
      rw [show cokernel.π (incomingBoundary K p n) ≫
          (commonBoundarySequence K p n).f = _ from
        CategoryTheory.KernelCompositeBoundaryQuotient.sequence_π_f _ _ _]

@[reassoc]
theorem gradeToFiniteDetectedQuotient_obstruction_zero (p n : ℤ) :
    gradeToFiniteDetectedQuotient K p n ≫ (commonBoundarySequence K p n).g = 0 := by
  rw [gradeToFiniteDetectedQuotient, Category.assoc,
    (commonBoundarySequence K p n).zero, comp_zero]

/-- The restricted first-layer connecting map remains the obstruction. -/
theorem commonBoundarySequence_f_isIso_iff (p n : ℤ) :
    IsIso (commonBoundarySequence K p n).f ↔
      kernel.ι (inverseConnecting K p n) ≫ connecting K p n = 0 := by
  exact (CategoryTheory.KernelCompositeBoundaryQuotient.sequence_f_isIso_iff
    _ _ _).trans
      (CategoryTheory.KernelCompositeBoundaryQuotient.connecting_eq_zero_iff _ _)

end FiniteQuotientDetection

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
