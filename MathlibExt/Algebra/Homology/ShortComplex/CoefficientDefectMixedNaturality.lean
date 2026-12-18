/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientArrowMixedNaturality
public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectSourceCharacteristics

/-!
# Actual mixed source-coefficient naturality of coefficient defects

Let C,D be abelian, F,G:C⥤D preserve zero morphisms, τ:F⟶G and
ψ:S⟶T be an arbitrary actual short-complex morphism. The coefficient
and source maps of the original incoming and outgoing defects commute.
The quotient projection and kernel inclusion reduce these identities
to the actual native kernel/cokernel source-coefficient squares.

Neither source exactness, one-zero differentials, coefficient invertibility
nor primitive diagram preservation is required for these mixed identities.
All maps retain their original order, components and independent universes.

Source: actual defect source characteristics and native mixed coefficient-arrow naturality.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Actual incoming coefficient and source defect maps commute.**

For C,D,F,G,τ,ψ:S⟶T as above,
\[
 D_L(S,\tau)D_L(\psi,G)=D_L(\psi,F)D_L(T,\tau).
\]
This identity holds for the original defect constructions before exactness assumptions.

Source: actual incoming source/coefficient projection characteristics. -/
lemma incomingCoefficientDefectMap_source_naturality
    {S T : ShortComplex C} {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) (ψ : S ⟶ T) :
    incomingCoefficientDefectMap S τ ≫ incomingCoefficientDefectSourceMap ψ G =
      incomingCoefficientDefectSourceMap ψ F ≫ incomingCoefficientDefectMap T τ := by
  let pF := kernel.map (F.map S.g) (F.map T.g) (F.map ψ.τ₂) (F.map ψ.τ₃)
    (by rw [← F.map_comp, ← F.map_comp, ψ.comm₂₃])
  let pG := kernel.map (G.map S.g) (G.map T.g) (G.map ψ.τ₂) (G.map ψ.τ₃)
    (by rw [← G.map_comp, ← G.map_comp, ψ.comm₂₃])
  let kS := kernel.map (F.map S.g) (G.map S.g)
    (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
  let kT := kernel.map (F.map T.g) (G.map T.g)
    (τ.app T.X₂) (τ.app T.X₃) (τ.naturality T.g)
  apply (cancel_epi (cokernel.π (kernelComparison S.g F))).1
  calc
    cokernel.π (kernelComparison S.g F) ≫
        (incomingCoefficientDefectMap S τ ≫ incomingCoefficientDefectSourceMap ψ G) =
        (cokernel.π (kernelComparison S.g F) ≫ incomingCoefficientDefectMap S τ) ≫
          incomingCoefficientDefectSourceMap ψ G := (Category.assoc _ _ _).symm
    _ = (kS ≫ cokernel.π (kernelComparison S.g G)) ≫
        incomingCoefficientDefectSourceMap ψ G :=
      congrArg (fun z => z ≫ incomingCoefficientDefectSourceMap ψ G)
        (incomingCoefficientDefectMap_π S τ)
    _ = kS ≫ (cokernel.π (kernelComparison S.g G) ≫
        incomingCoefficientDefectSourceMap ψ G) := Category.assoc _ _ _
    _ = kS ≫ (pG ≫ cokernel.π (kernelComparison T.g G)) :=
      congrArg (fun z => kS ≫ z) (incomingCoefficientDefectSourceMap_π ψ G)
    _ = (kS ≫ pG) ≫ cokernel.π (kernelComparison T.g G) := (Category.assoc _ _ _).symm
    _ = (pF ≫ kT) ≫ cokernel.π (kernelComparison T.g G) :=
      congrArg (fun z => z ≫ cokernel.π (kernelComparison T.g G))
        (coefficientKernelMap_source_naturality τ ψ)
    _ = pF ≫ (kT ≫ cokernel.π (kernelComparison T.g G)) := Category.assoc _ _ _
    _ = pF ≫ (cokernel.π (kernelComparison T.g F) ≫ incomingCoefficientDefectMap T τ) :=
      congrArg (fun z => pF ≫ z) (incomingCoefficientDefectMap_π T τ).symm
    _ = (pF ≫ cokernel.π (kernelComparison T.g F)) ≫ incomingCoefficientDefectMap T τ :=
      (Category.assoc _ _ _).symm
    _ = (cokernel.π (kernelComparison S.g F) ≫ incomingCoefficientDefectSourceMap ψ F) ≫
        incomingCoefficientDefectMap T τ :=
      congrArg (fun z => z ≫ incomingCoefficientDefectMap T τ)
        (incomingCoefficientDefectSourceMap_π ψ F).symm
    _ = cokernel.π (kernelComparison S.g F) ≫
        (incomingCoefficientDefectSourceMap ψ F ≫ incomingCoefficientDefectMap T τ) :=
      Category.assoc _ _ _

/-- **Actual outgoing coefficient and source defect maps commute.**

For the same original categories, coefficients and ψ:S⟶T,
\[
 D_R(S,\tau)D_R(\psi,G)=D_R(\psi,F)D_R(T,\tau).
\]
The actual native inclusion square proves the identity without coefficient exactness.

Source: actual outgoing source/coefficient inclusion characteristics. -/
lemma outgoingCoefficientDefectMap_source_naturality
    {S T : ShortComplex C} {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) (ψ : S ⟶ T) :
    outgoingCoefficientDefectMap S τ ≫ outgoingCoefficientDefectSourceMap ψ G =
      outgoingCoefficientDefectSourceMap ψ F ≫ outgoingCoefficientDefectMap T τ := by
  let pF := cokernel.map (F.map S.f) (F.map T.f) (F.map ψ.τ₁) (F.map ψ.τ₂)
    (by rw [← F.map_comp, ← F.map_comp, ψ.comm₁₂])
  let pG := cokernel.map (G.map S.f) (G.map T.f) (G.map ψ.τ₁) (G.map ψ.τ₂)
    (by rw [← G.map_comp, ← G.map_comp, ψ.comm₁₂])
  let qS := cokernel.map (F.map S.f) (G.map S.f)
    (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
  let qT := cokernel.map (F.map T.f) (G.map T.f)
    (τ.app T.X₁) (τ.app T.X₂) (τ.naturality T.f)
  apply (cancel_mono (kernel.ι (cokernelComparison T.f G))).1
  calc
    (outgoingCoefficientDefectMap S τ ≫ outgoingCoefficientDefectSourceMap ψ G) ≫
        kernel.ι (cokernelComparison T.f G) =
        outgoingCoefficientDefectMap S τ ≫ (outgoingCoefficientDefectSourceMap ψ G ≫
          kernel.ι (cokernelComparison T.f G)) := Category.assoc _ _ _
    _ = outgoingCoefficientDefectMap S τ ≫ (kernel.ι (cokernelComparison S.f G) ≫ pG) :=
      congrArg (fun z => outgoingCoefficientDefectMap S τ ≫ z)
        (outgoingCoefficientDefectSourceMap_ι ψ G)
    _ = (outgoingCoefficientDefectMap S τ ≫ kernel.ι (cokernelComparison S.f G)) ≫ pG :=
      (Category.assoc _ _ _).symm
    _ = (kernel.ι (cokernelComparison S.f F) ≫ qS) ≫ pG :=
      congrArg (fun z => z ≫ pG) (outgoingCoefficientDefectMap_ι S τ)
    _ = kernel.ι (cokernelComparison S.f F) ≫ (qS ≫ pG) := Category.assoc _ _ _
    _ = kernel.ι (cokernelComparison S.f F) ≫ (pF ≫ qT) :=
      congrArg (fun z => kernel.ι (cokernelComparison S.f F) ≫ z)
        (coefficientCokernelMap_source_naturality τ ψ)
    _ = (kernel.ι (cokernelComparison S.f F) ≫ pF) ≫ qT := (Category.assoc _ _ _).symm
    _ = (outgoingCoefficientDefectSourceMap ψ F ≫ kernel.ι (cokernelComparison T.f F)) ≫
        qT := congrArg (fun z => z ≫ qT) (outgoingCoefficientDefectSourceMap_ι ψ F).symm
    _ = outgoingCoefficientDefectSourceMap ψ F ≫ (kernel.ι (cokernelComparison T.f F) ≫ qT) :=
      Category.assoc _ _ _
    _ = outgoingCoefficientDefectSourceMap ψ F ≫ (outgoingCoefficientDefectMap T τ ≫
        kernel.ι (cokernelComparison T.f G)) :=
      congrArg (fun z => outgoingCoefficientDefectSourceMap ψ F ≫ z)
        (outgoingCoefficientDefectMap_ι T τ).symm
    _ = (outgoingCoefficientDefectSourceMap ψ F ≫ outgoingCoefficientDefectMap T τ) ≫
        kernel.ι (cokernelComparison T.f G) := (Category.assoc _ _ _).symm

end CategoryTheory.ShortComplex
