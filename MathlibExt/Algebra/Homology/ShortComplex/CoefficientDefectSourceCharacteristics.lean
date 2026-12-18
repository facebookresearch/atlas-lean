/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectMaps

/-!
# Actual source-map projection and inclusion characteristics of coefficient defects

Let C,D be abelian with independent universes, F:C⥤D preserve zero
morphisms and ψ:S⟶T be an arbitrary actual short-complex morphism. The
published incoming and outgoing coefficient-defect source maps preserve
their original native quotient projections and kernel inclusions.

These statements expose the actual native kernel/cokernel source maps
inside those existing constructions. Neither source exactness nor a
preserved source diagram is imposed.

Source: the existing defect source-map definitions and native kernel/cokernel characteristics.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The actual incoming-defect source map preserves its original quotient projection.**

For C,D,F,ψ:S⟶T as above, let pF be the native source kernel map on S.g,T.g. Then
\[
 \pi_{\kappa_{S,F}}D_L(\psi,F)=p_F\pi_{\kappa_{T,F}}.
\]
The displayed projection is that of the original kernelComparison.

Source: incomingCoefficientDefectSourceMap and native cokernel.π_desc. -/
lemma incomingCoefficientDefectSourceMap_π
    {S T : ShortComplex C} (ψ : S ⟶ T) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    cokernel.π (kernelComparison S.g F) ≫ incomingCoefficientDefectSourceMap ψ F =
      kernel.map (F.map S.g) (F.map T.g) (F.map ψ.τ₂) (F.map ψ.τ₃)
        (by rw [← F.map_comp, ← F.map_comp, ψ.comm₂₃]) ≫
        cokernel.π (kernelComparison T.g F) := by
  unfold incomingCoefficientDefectSourceMap
  exact cokernel.π_desc _ _ _

/-- **The actual outgoing-defect source map preserves its original kernel inclusion.**

For the same data, let pF be the native source cokernel map on S.f,T.f. Then
\[
 D_R(\psi,F)\iota_{\lambda_{T,F}}=\iota_{\lambda_{S,F}}p_F.
\]
The inclusion is the native kernel of the original cokernelComparison.

Source: outgoingCoefficientDefectSourceMap and native kernel.lift_ι. -/
lemma outgoingCoefficientDefectSourceMap_ι
    {S T : ShortComplex C} (ψ : S ⟶ T) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    outgoingCoefficientDefectSourceMap ψ F ≫ kernel.ι (cokernelComparison T.f F) =
      kernel.ι (cokernelComparison S.f F) ≫
        cokernel.map (F.map S.f) (F.map T.f) (F.map ψ.τ₁) (F.map ψ.τ₂)
          (by rw [← F.map_comp, ← F.map_comp, ψ.comm₁₂]) := by
  unfold outgoingCoefficientDefectSourceMap
  exact kernel.lift_ι _ _ _

end CategoryTheory.ShortComplex
