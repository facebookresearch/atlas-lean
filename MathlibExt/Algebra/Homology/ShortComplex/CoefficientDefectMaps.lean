/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientComparisonDefects

/-!
# Actual source and coefficient maps on native comparison defects

Let C,D be abelian with independent universes and F : C ⥤ D preserve zero
morphisms. A native ShortComplex morphism ψ : S ⟶ T gives the actual
kernel/cokernel squares of the two source arrows. The existing comparison
naturality interfaces then give maps on the cokernel-of-kernel-comparison
and kernel-of-cokernel-comparison defect objects.

A noninvertible coefficient transformation τ : F ⟶ G gives the corresponding
native comparison squares at fixed S. Their defect maps preserve the actual
native quotient projections and kernel inclusions. No source exactness,
preserved diagram or expected map is supplied at this stage.

Products are diagrammatic. No general endomorphism-arrow or polynomial factory is defined.

Source: native comparison naturality and actual kernel/cokernel map constructors.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **A coefficient transformation gives the actual kernel-comparison square of the source second
arrow.**

For C,D abelian, zero-preserving F,G, τ : F ⟶ G and S : ShortComplex C,
let κτ be the native kernel.map of τ's square on S.g. Then
\[
 \operatorname{kernelComparison}(S.g,F)\,\kappa_\tau
 =\tau_{\ker(S.g)}\,\operatorname{kernelComparison}(S.g,G).
\]
The square uses original native inclusions, without a preservation premise.

Source: kernelComparison_comp_ι, kernel.lift_ι and τ.naturality. -/
lemma kernelComparison_coefficient_naturality
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    kernelComparison S.g F ≫
        kernel.map (F.map S.g) (G.map S.g) (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g) =
      τ.app (kernel S.g) ≫ kernelComparison S.g G := by
  apply (cancel_mono (kernel.ι (G.map S.g))).1
  calc
    _ = (kernelComparison S.g F ≫ kernel.ι (F.map S.g)) ≫ τ.app S.X₂ := by
      rw [Category.assoc, kernel.lift_ι, ← Category.assoc]
    _ = F.map (kernel.ι S.g) ≫ τ.app S.X₂ := by rw [kernelComparison_comp_ι]
    _ = τ.app (kernel S.g) ≫ G.map (kernel.ι S.g) := τ.naturality _
    _ = _ := by rw [Category.assoc, kernelComparison_comp_ι]

/-- **A coefficient transformation gives the actual cokernel-comparison square of the source first
arrow.**

For the same categories, coefficients and original S, let qτ be the native
cokernel.map of τ's square on S.f. The actual comparisons satisfy
\[
 \operatorname{cokernelComparison}(S.f,F)\,\tau_{\operatorname{coker}(S.f)}
 =q_\tau\,\operatorname{cokernelComparison}(S.f,G).
\]
The original native quotient projections determine the equation.

Source: π_comp_cokernelComparison, cokernel.π_desc and τ.naturality. -/
lemma cokernelComparison_coefficient_naturality
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    cokernelComparison S.f F ≫ τ.app (cokernel S.f) =
      cokernel.map (F.map S.f) (G.map S.f) (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f) ≫
        cokernelComparison S.f G := by
  apply (cancel_epi (cokernel.π (F.map S.f))).1
  calc
    _ = F.map (cokernel.π S.f) ≫ τ.app (cokernel S.f) := by
      rw [← Category.assoc, π_comp_cokernelComparison]
    _ = τ.app S.X₂ ≫ G.map (cokernel.π S.f) := τ.naturality _
    _ = _ := by
      symm
      rw [← Category.assoc, cokernel.π_desc, Category.assoc, π_comp_cokernelComparison]

/-- **A noninvertible coefficient transformation gives the actual incoming-defect map.**

For C,D,F,G,τ and S as above, the proved native comparison square constructs
\[
 D_L(S,F)\longrightarrow D_L(S,G).
\]
The map is the cokernel.map of the actual kernel-comparison square.

Source: kernelComparison_coefficient_naturality and native cokernel.map. -/
noncomputable def incomingCoefficientDefectMap
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    incomingCoefficientDefect S F ⟶ incomingCoefficientDefect S G :=
  cokernel.map (kernelComparison S.g F) (kernelComparison S.g G)
    (τ.app (kernel S.g))
    (kernel.map (F.map S.g) (G.map S.g) (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g))
    (kernelComparison_coefficient_naturality S τ)

/-- **A noninvertible coefficient transformation gives the actual outgoing-defect map.**

For the same abelian categories and original data, the proved cokernel-comparison square gives
\[
 D_R(S,F)\longrightarrow D_R(S,G).
\]
The map is the native kernel.map of this actual comparison square.

Source: cokernelComparison_coefficient_naturality and native kernel.map. -/
noncomputable def outgoingCoefficientDefectMap
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    outgoingCoefficientDefect S F ⟶ outgoingCoefficientDefect S G :=
  kernel.map (cokernelComparison S.f F) (cokernelComparison S.f G)
    (cokernel.map (F.map S.f) (G.map S.f) (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f))
    (τ.app (cokernel S.f)) (cokernelComparison_coefficient_naturality S τ)

/-- **The incoming coefficient-defect map keeps the original native quotient projection.**

For C,D,F,G,τ,S, with κτ the actual mapped-arrow kernel map,
\[
 \pi_{D_L(S,F)}\,D_L(\tau)=\kappa_\tau\,\pi_{D_L(S,G)}.
\]
The projection is that of the native kernel comparison, not a supplied representative.

Source: native cokernel.π_desc. -/
lemma incomingCoefficientDefectMap_π
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    cokernel.π (kernelComparison S.g F) ≫ incomingCoefficientDefectMap S τ =
      kernel.map (F.map S.g) (G.map S.g) (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g) ≫
        cokernel.π (kernelComparison S.g G) :=
  cokernel.π_desc _ _ _

/-- **The outgoing coefficient-defect map keeps the original native kernel inclusion.**

For the same original categories and coefficients, with qτ the mapped-arrow cokernel map,
\[
 D_R(\tau)\,\iota_{D_R(S,G)}=\iota_{D_R(S,F)}\,q_\tau.
\]
The native comparison-kernel objects remain unchanged.

Source: native kernel.lift_ι. -/
lemma outgoingCoefficientDefectMap_ι
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    outgoingCoefficientDefectMap S τ ≫ kernel.ι (cokernelComparison S.f G) =
      kernel.ι (cokernelComparison S.f F) ≫
        cokernel.map (F.map S.f) (G.map S.f) (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f) :=
  kernel.lift_ι _ _ _

/-- **An original native short-complex morphism gives the actual incoming-defect map.**

For C,D abelian, zero-preserving F and ψ : S ⟶ T, native source comparison naturality constructs
\[
 D_L(S,F)\longrightarrow D_L(T,F).
\]
Its two side maps are the original source-arrow kernel map and its actual coefficient image.

Source: native kernelComparison_comp_kernel_map and cokernel.map. -/
noncomputable def incomingCoefficientDefectSourceMap
    {S T : ShortComplex C} (ψ : S ⟶ T) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    incomingCoefficientDefect S F ⟶ incomingCoefficientDefect T F :=
  cokernel.map (kernelComparison S.g F) (kernelComparison T.g F)
    (F.map (kernel.map S.g T.g ψ.τ₂ ψ.τ₃ ψ.comm₂₃.symm))
    (kernel.map (F.map S.g) (F.map T.g) (F.map ψ.τ₂) (F.map ψ.τ₃)
      (by rw [← F.map_comp, ← F.map_comp]; exact F.congr_map ψ.comm₂₃.symm))
    (kernelComparison_comp_kernel_map (f := S.g) (G := F)
      (g := T.g) (p := ψ.τ₂) (q := ψ.τ₃) ψ.comm₂₃.symm)

/-- **An original native short-complex morphism gives the actual outgoing-defect map.**

For the same abelian categories, coefficient and ψ : S ⟶ T,
\[
 D_R(S,F)\longrightarrow D_R(T,F)
\]
is constructed from the native cokernel-comparison source square.

Source: native cokernel_map_comp_cokernelComparison and kernel.map. -/
noncomputable def outgoingCoefficientDefectSourceMap
    {S T : ShortComplex C} (ψ : S ⟶ T) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    outgoingCoefficientDefect S F ⟶ outgoingCoefficientDefect T F :=
  kernel.map (cokernelComparison S.f F) (cokernelComparison T.f F)
    (cokernel.map (F.map S.f) (F.map T.f) (F.map ψ.τ₁) (F.map ψ.τ₂)
      (by rw [← F.map_comp, ← F.map_comp]; exact F.congr_map ψ.comm₁₂.symm))
    (F.map (cokernel.map S.f T.f ψ.τ₁ ψ.τ₂ ψ.comm₁₂.symm))
    (cokernel_map_comp_cokernelComparison (f := S.f) (G := F)
      (g := T.f) (p := ψ.τ₁) (q := ψ.τ₂) ψ.comm₁₂.symm).symm

end CategoryTheory.ShortComplex

