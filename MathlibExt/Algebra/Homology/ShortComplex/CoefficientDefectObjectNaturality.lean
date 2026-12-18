/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectMaps

/-!
# Actual source and coefficient naturality of the one-zero defect objects

For an actually exact incoming-zero source, the incoming defect is the
kernel of the mapped source arrow. For an actually exact outgoing-zero
source, the outgoing defect is the cokernel of the mapped source arrow.
These constructed native object isomorphisms retain original coefficient
transformations and original ShortComplex morphisms.

Let C,D be abelian with independent universes and all coefficient functors
preserve zero morphisms. No preserved diagram, expected object comparison
or invertibility of a coefficient transformation is supplied.

Source: native comparison maps and actual defect projection/inclusion characteristics.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The incoming defect-to-kernel isomorphism preserves actual coefficient maps.**

For C,D,F,G,τ,S with actual S.Exact and S.f=0, let iF,iG be the actual incoming
defect object isomorphisms and κτ the native mapped-arrow kernel map. Then
\[
 D_L(\tau)\,i_G.\mathrm{hom}=i_F.\mathrm{hom}\,\kappa_\tau.
\]
The actual defect quotient projections determine the equality.

Source: incoming defect projection and native zero-comparison cokernel characteristic. -/
lemma incomingCoefficientDefectTargetIso_coefficient_naturality
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hf : S.f = 0) :
    incomingCoefficientDefectMap S τ ≫ (incomingCoefficientDefectTargetIso S G hS hf).hom =
      (incomingCoefficientDefectTargetIso S F hS hf).hom ≫
        kernel.map (F.map S.g) (G.map S.g) (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g) := by
  apply (cancel_epi (cokernel.π (kernelComparison S.g F))).1
  calc
    _ = kernel.map (F.map S.g) (G.map S.g) (τ.app S.X₂) (τ.app S.X₃)
        (τ.naturality S.g) := by
      rw [← Category.assoc, incomingCoefficientDefectMap_π, Category.assoc,
        incomingCoefficientDefectTargetIso_π_hom, Category.comp_id]
    _ = _ := by
      symm
      rw [← Category.assoc, incomingCoefficientDefectTargetIso_π_hom, Category.id_comp]

/-- **The outgoing defect-to-cokernel isomorphism preserves actual coefficient maps.**

For the same abelian categories and coefficients, with actual S.Exact and S.g=0,
let qτ be the native mapped-arrow cokernel map. The constructed object charts satisfy
\[
 D_R(\tau)\,i_G.\mathrm{hom}=i_F.\mathrm{hom}\,q_\tau.
\]
Both defect inclusions are the actual native cokernel-comparison kernels.

Source: outgoing defect inclusion and native zero-comparison kernel characteristic. -/
lemma outgoingCoefficientDefectSourceIso_coefficient_naturality
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hg : S.g = 0) :
    outgoingCoefficientDefectMap S τ ≫ (outgoingCoefficientDefectSourceIso S G hS hg).hom =
      (outgoingCoefficientDefectSourceIso S F hS hg).hom ≫
        cokernel.map (F.map S.f) (G.map S.f) (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f) := by
  rw [outgoingCoefficientDefectSourceIso_hom S G hS hg,
    outgoingCoefficientDefectSourceIso_hom S F hS hg, outgoingCoefficientDefectMap_ι]

/-- **The incoming defect-to-kernel isomorphism preserves actual original-source maps.**

For C,D,F and ψ : S ⟶ T with actual S,T exact and S.f=T.f=0, let κψ be
the native kernel map of the original mapped source-arrow square. Then
\[
 D_L(\psi,F)\,i_T.\mathrm{hom}=i_S.\mathrm{hom}\,\kappa_\psi.
\]
The source maps are F applied to the actual ShortComplex components.

Source: native cokernel.π_desc and the actual incoming-defect object characteristic. -/
lemma incomingCoefficientDefectTargetIso_source_naturality
    {S T : ShortComplex C} (ψ : S ⟶ T) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hT : T.Exact) (hfS : S.f = 0) (hfT : T.f = 0) :
    incomingCoefficientDefectSourceMap ψ F ≫
        (incomingCoefficientDefectTargetIso T F hT hfT).hom =
      (incomingCoefficientDefectTargetIso S F hS hfS).hom ≫
        kernel.map (F.map S.g) (F.map T.g) (F.map ψ.τ₂) (F.map ψ.τ₃)
          (by rw [← F.map_comp, ← F.map_comp]; exact F.congr_map ψ.comm₂₃.symm) := by
  apply (cancel_epi (cokernel.π (kernelComparison S.g F))).1
  change cokernel.π _ ≫ (cokernel.map _ _ _ _ _ ≫ _) = _
  calc
    _ = kernel.map (F.map S.g) (F.map T.g) (F.map ψ.τ₂) (F.map ψ.τ₃)
        (by rw [← F.map_comp, ← F.map_comp]; exact F.congr_map ψ.comm₂₃.symm) := by
      rw [← Category.assoc, cokernel.π_desc, Category.assoc,
        incomingCoefficientDefectTargetIso_π_hom, Category.comp_id]
    _ = _ := by
      symm
      rw [← Category.assoc, incomingCoefficientDefectTargetIso_π_hom, Category.id_comp]

/-- **The outgoing defect-to-cokernel isomorphism preserves actual original-source maps.**

For C,D,F and ψ : S ⟶ T with actual S,T exact and S.g=T.g=0,
let qψ be the native mapped source-arrow cokernel map. Then
\[
 D_R(\psi,F)\,i_T.\mathrm{hom}=i_S.\mathrm{hom}\,q_\psi.
\]
The original mapped ShortComplex components and native inclusions remain unchanged.

Source: native kernel.lift_ι and the actual outgoing-defect object characteristic. -/
lemma outgoingCoefficientDefectSourceIso_source_naturality
    {S T : ShortComplex C} (ψ : S ⟶ T) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hT : T.Exact) (hgS : S.g = 0) (hgT : T.g = 0) :
    outgoingCoefficientDefectSourceMap ψ F ≫
        (outgoingCoefficientDefectSourceIso T F hT hgT).hom =
      (outgoingCoefficientDefectSourceIso S F hS hgS).hom ≫
        cokernel.map (F.map S.f) (F.map T.f) (F.map ψ.τ₁) (F.map ψ.τ₂)
          (by rw [← F.map_comp, ← F.map_comp]; exact F.congr_map ψ.comm₁₂.symm) := by
  rw [outgoingCoefficientDefectSourceIso_hom T F hT hgT,
    outgoingCoefficientDefectSourceIso_hom S F hS hgS]
  exact kernel.lift_ι _ _ _

end CategoryTheory.ShortComplex

