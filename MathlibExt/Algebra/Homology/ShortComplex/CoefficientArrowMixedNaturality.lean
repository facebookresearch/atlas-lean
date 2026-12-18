/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Mixed source and coefficient naturality of actual kernel and cokernel maps

Let C,D be categories with zero morphisms and independent universes,
F,G:C⥤D arbitrary functors, τ:F⟶G and ψ:S⟶T an actual short-complex
morphism. The native kernel maps on S.g,T.g and cokernel maps on S.f,T.f
commute with the actual source maps supplied by ψ. Only the four relevant
kernels or cokernels in D are required.

The coefficient square uses τ.naturality at the original middle map ψ.τ₂.
No functor zero preservation, source exactness, invertibility or global
limit/colimit assumption is imposed.

Source: native inclusion/projection characteristics and coefficient naturality.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]

/-- **The native coefficient kernel maps commute with the actual source morphism.**

For C,D,F,G,τ,ψ:S⟶T and the four kernels of F(S.g),G(S.g),F(T.g),G(T.g),
let pF,pG be the native source kernel maps supplied by ψ. Then
\[
 k_{S,\tau}p_G=p_Fk_{T,\tau}.
\]
All maps use the original coefficient and source components.

Source: kernel.lift_ι and τ.naturality ψ.τ₂. -/
lemma coefficientKernelMap_source_naturality
    {S T : ShortComplex C} {F G : C ⥤ D} (τ : F ⟶ G) (ψ : S ⟶ T)
    [HasKernel (F.map S.g)] [HasKernel (G.map S.g)]
    [HasKernel (F.map T.g)] [HasKernel (G.map T.g)] :
    let pF := kernel.map (F.map S.g) (F.map T.g) (F.map ψ.τ₂) (F.map ψ.τ₃)
      (by rw [← F.map_comp, ← F.map_comp, ψ.comm₂₃])
    let pG := kernel.map (G.map S.g) (G.map T.g) (G.map ψ.τ₂) (G.map ψ.τ₃)
      (by rw [← G.map_comp, ← G.map_comp, ψ.comm₂₃])
    kernel.map (F.map S.g) (G.map S.g)
        (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g) ≫ pG =
      pF ≫ kernel.map (F.map T.g) (G.map T.g)
        (τ.app T.X₂) (τ.app T.X₃) (τ.naturality T.g) := by
  let pF := kernel.map (F.map S.g) (F.map T.g) (F.map ψ.τ₂) (F.map ψ.τ₃)
    (by rw [← F.map_comp, ← F.map_comp, ψ.comm₂₃])
  let pG := kernel.map (G.map S.g) (G.map T.g) (G.map ψ.τ₂) (G.map ψ.τ₃)
    (by rw [← G.map_comp, ← G.map_comp, ψ.comm₂₃])
  let kS := kernel.map (F.map S.g) (G.map S.g)
    (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
  let kT := kernel.map (F.map T.g) (G.map T.g)
    (τ.app T.X₂) (τ.app T.X₃) (τ.naturality T.g)
  apply (cancel_mono (kernel.ι (G.map T.g))).1
  calc
    (kS ≫ pG) ≫ kernel.ι (G.map T.g) =
        kS ≫ (pG ≫ kernel.ι (G.map T.g)) := Category.assoc _ _ _
    _ = kS ≫ (kernel.ι (G.map S.g) ≫ G.map ψ.τ₂) :=
      congrArg (fun z => kS ≫ z) (kernel.lift_ι _ _ _)
    _ = (kS ≫ kernel.ι (G.map S.g)) ≫ G.map ψ.τ₂ := (Category.assoc _ _ _).symm
    _ = (kernel.ι (F.map S.g) ≫ τ.app S.X₂) ≫ G.map ψ.τ₂ :=
      congrArg (fun z => z ≫ G.map ψ.τ₂) (kernel.lift_ι _ _ _)
    _ = kernel.ι (F.map S.g) ≫ (τ.app S.X₂ ≫ G.map ψ.τ₂) := Category.assoc _ _ _
    _ = kernel.ι (F.map S.g) ≫ (F.map ψ.τ₂ ≫ τ.app T.X₂) :=
      congrArg (fun z => kernel.ι (F.map S.g) ≫ z) (τ.naturality ψ.τ₂).symm
    _ = (kernel.ι (F.map S.g) ≫ F.map ψ.τ₂) ≫ τ.app T.X₂ :=
      (Category.assoc _ _ _).symm
    _ = (pF ≫ kernel.ι (F.map T.g)) ≫ τ.app T.X₂ :=
      congrArg (fun z => z ≫ τ.app T.X₂) (kernel.lift_ι _ _ _).symm
    _ = pF ≫ (kernel.ι (F.map T.g) ≫ τ.app T.X₂) := Category.assoc _ _ _
    _ = pF ≫ (kT ≫ kernel.ι (G.map T.g)) :=
      congrArg (fun z => pF ≫ z) (kernel.lift_ι _ _ _).symm
    _ = (pF ≫ kT) ≫ kernel.ι (G.map T.g) := (Category.assoc _ _ _).symm

/-- **The native coefficient cokernel maps commute with the actual source morphism.**

For the same category data and the four cokernels of F(S.f),G(S.f),F(T.f),G(T.f),
let pF,pG be the actual source cokernel maps supplied by ψ. Then
\[
 q_{S,\tau}p_G=p_Fq_{T,\tau}.
\]
The projection square uses only the original middle component naturality.

Source: cokernel.π_desc and τ.naturality ψ.τ₂. -/
lemma coefficientCokernelMap_source_naturality
    {S T : ShortComplex C} {F G : C ⥤ D} (τ : F ⟶ G) (ψ : S ⟶ T)
    [HasCokernel (F.map S.f)] [HasCokernel (G.map S.f)]
    [HasCokernel (F.map T.f)] [HasCokernel (G.map T.f)] :
    let pF := cokernel.map (F.map S.f) (F.map T.f) (F.map ψ.τ₁) (F.map ψ.τ₂)
      (by rw [← F.map_comp, ← F.map_comp, ψ.comm₁₂])
    let pG := cokernel.map (G.map S.f) (G.map T.f) (G.map ψ.τ₁) (G.map ψ.τ₂)
      (by rw [← G.map_comp, ← G.map_comp, ψ.comm₁₂])
    cokernel.map (F.map S.f) (G.map S.f)
        (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f) ≫ pG =
      pF ≫ cokernel.map (F.map T.f) (G.map T.f)
        (τ.app T.X₁) (τ.app T.X₂) (τ.naturality T.f) := by
  let pF := cokernel.map (F.map S.f) (F.map T.f) (F.map ψ.τ₁) (F.map ψ.τ₂)
    (by rw [← F.map_comp, ← F.map_comp, ψ.comm₁₂])
  let pG := cokernel.map (G.map S.f) (G.map T.f) (G.map ψ.τ₁) (G.map ψ.τ₂)
    (by rw [← G.map_comp, ← G.map_comp, ψ.comm₁₂])
  let qS := cokernel.map (F.map S.f) (G.map S.f)
    (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
  let qT := cokernel.map (F.map T.f) (G.map T.f)
    (τ.app T.X₁) (τ.app T.X₂) (τ.naturality T.f)
  apply (cancel_epi (cokernel.π (F.map S.f))).1
  calc
    cokernel.π (F.map S.f) ≫ (qS ≫ pG) =
        (cokernel.π (F.map S.f) ≫ qS) ≫ pG := (Category.assoc _ _ _).symm
    _ = (τ.app S.X₂ ≫ cokernel.π (G.map S.f)) ≫ pG :=
      congrArg (fun z => z ≫ pG) (cokernel.π_desc _ _ _)
    _ = τ.app S.X₂ ≫ (cokernel.π (G.map S.f) ≫ pG) := Category.assoc _ _ _
    _ = τ.app S.X₂ ≫ (G.map ψ.τ₂ ≫ cokernel.π (G.map T.f)) :=
      congrArg (fun z => τ.app S.X₂ ≫ z) (cokernel.π_desc _ _ _)
    _ = (τ.app S.X₂ ≫ G.map ψ.τ₂) ≫ cokernel.π (G.map T.f) :=
      (Category.assoc _ _ _).symm
    _ = (F.map ψ.τ₂ ≫ τ.app T.X₂) ≫ cokernel.π (G.map T.f) :=
      congrArg (fun z => z ≫ cokernel.π (G.map T.f)) (τ.naturality ψ.τ₂).symm
    _ = F.map ψ.τ₂ ≫ (τ.app T.X₂ ≫ cokernel.π (G.map T.f)) := Category.assoc _ _ _
    _ = F.map ψ.τ₂ ≫ (cokernel.π (F.map T.f) ≫ qT) :=
      congrArg (fun z => F.map ψ.τ₂ ≫ z) (cokernel.π_desc _ _ _).symm
    _ = (F.map ψ.τ₂ ≫ cokernel.π (F.map T.f)) ≫ qT := (Category.assoc _ _ _).symm
    _ = (cokernel.π (F.map S.f) ≫ pF) ≫ qT :=
      congrArg (fun z => z ≫ qT) (cokernel.π_desc _ _ _).symm
    _ = cokernel.π (F.map S.f) ≫ (pF ≫ qT) := Category.assoc _ _ _

end CategoryTheory.ShortComplex
