/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientComparisonDefects

/-!
# Actual native homology models for one-zero coefficient defects

Let C,D be abelian with independent universes, F : C ⥤ D preserve zero
morphisms and S : ShortComplex C be actually exact. For S.f=0, the mapped
short complex has zero first arrow and its homology is its native cycles.
The canonical cycle/kernel comparison and incoming coefficient defect identify
that homology with cokernel(kernelComparison S.g F).

For S.g=0 the dual native homology/opcycles comparison identifies mapped
homology with kernel(cokernelComparison S.f F). Both comparisons are constructed
from native isomorphisms and actual zero comparison arrows. No kernel/cokernel
preservation or expected homology isomorphism is supplied.

Source: native asIsoHomologyπ/asIsoHomologyι and actual coefficient comparison defects.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Actual mapped homology of an exact incoming-zero source is its native coefficient defect.**

For C,D,F,S with actual S.Exact and S.f=0,
\[
 (S.\mathrm{map}\,F).\mathrm{homology}
 \cong\operatorname{coker}(\operatorname{kernelComparison}(S.g,F)).
\]
The source cycles and defect quotient are the actual native objects.

Source: native cycle/kernel and homology projection isomorphisms and
incomingCoefficientDefectTargetIso. -/
noncomputable def incomingCoefficientDefectHomologyIso
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hf : S.f = 0) :
    (S.map F).homology ≅ incomingCoefficientDefect S F := by
  have hfF : (S.map F).f = 0 := by change F.map S.f = 0; rw [hf, F.map_zero]
  exact (((S.map F).isoCyclesOfIsLimit (kernelIsKernel (S.map F).g)) ≪≫
    (S.map F).asIsoHomologyπ hfF).symm ≪≫
    (incomingCoefficientDefectTargetIso S F hS hf).symm

/-- **Actual mapped homology of an exact outgoing-zero source is its native coefficient defect.**

For the same abelian categories, zero-preserving F and actual S.Exact with S.g=0,
\[
 (S.\mathrm{map}\,F).\mathrm{homology}
 \cong\ker(\operatorname{cokernelComparison}(S.f,F)).
\]
The mapped opcycles and defect inclusion are the actual native objects.

Source: native homology/opcycles and opcycles/cokernel isomorphisms and
outgoingCoefficientDefectSourceIso. -/
noncomputable def outgoingCoefficientDefectHomologyIso
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hg : S.g = 0) :
    (S.map F).homology ≅ outgoingCoefficientDefect S F := by
  have hgF : (S.map F).g = 0 := by change F.map S.g = 0; rw [hg, F.map_zero]
  exact (S.map F).asIsoHomologyι hgF ≪≫
    ((S.map F).isoOpcyclesOfIsColimit (cokernelIsCokernel (S.map F).f)).symm ≪≫
    (outgoingCoefficientDefectSourceIso S F hS hg).symm

/-- **The incoming homology model reads the actual defect quotient as a native cycle class.**

For actual incoming-zero exact data, let i be the constructed homology model
and c the native kernel-to-cycles comparison of S.map F. Then
\[
 \pi_{D_L}\,i.\mathrm{inv}=c.\mathrm{hom}\,(S\mathrm{map}F).\mathrm{homology}\pi.
\]
The quotient is the native cokernel of the original kernelComparison(S.g,F).

Source: incomingCoefficientDefectTargetIso_π_hom and native homology projection data. -/
lemma incomingCoefficientDefectHomologyIso_π_inv
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hf : S.f = 0) :
    cokernel.π (kernelComparison S.g F) ≫
        (incomingCoefficientDefectHomologyIso S F hS hf).inv =
      ((S.map F).isoCyclesOfIsLimit (kernelIsKernel (S.map F).g)).hom ≫
        (S.map F).homologyπ := by
  change cokernel.π _ ≫ ((incomingCoefficientDefectTargetIso S F hS hf).hom ≫
      (((S.map F).isoCyclesOfIsLimit (kernelIsKernel (S.map F).g)).hom ≫
        (S.map F).homologyπ)) = _
  rw [← Category.assoc, incomingCoefficientDefectTargetIso_π_hom, Category.id_comp]

/-- **The outgoing homology model preserves the actual defect kernel inclusion.**

For actual outgoing-zero exact data, let i be the homology model and q the
native cokernel-to-opcycles comparison of S.map F. Then
\[
 i.\mathrm{hom}\,\iota_{D_R}
 =(S\mathrm{map}F).\mathrm{homology}\iota\,q.\mathrm{inv}.
\]
The inclusion is the native kernel of cokernelComparison(S.f,F).

Source: outgoingCoefficientDefectSourceIso_hom and native homology inclusion data. -/
lemma outgoingCoefficientDefectHomologyIso_hom_ι
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hg : S.g = 0) :
    (outgoingCoefficientDefectHomologyIso S F hS hg).hom ≫
        kernel.ι (cokernelComparison S.f F) =
      (S.map F).homologyι ≫
        ((S.map F).isoOpcyclesOfIsColimit (cokernelIsCokernel (S.map F).f)).inv := by
  change ((S.map F).homologyι ≫
      ((S.map F).isoOpcyclesOfIsColimit (cokernelIsCokernel (S.map F).f)).inv ≫
      (outgoingCoefficientDefectSourceIso S F hS hg).inv) ≫ kernel.ι _ = _
  rw [← outgoingCoefficientDefectSourceIso_hom S F hS hg, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **Actual incoming-zero mapped exactness is vanishing of its native defect object.**

For C,D,F and an actually exact incoming-zero S,
\[
 (S.\mathrm{map}\,F).\mathrm{Exact}\iff\mathrm{IsZero}(D_L(S,F)).
\]
The actual homology model proves both directions without a preservation assumption.

Source: native exact_iff_isZero_homology and incomingCoefficientDefectHomologyIso. -/
lemma map_exact_iff_incomingCoefficientDefect_isZero
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hf : S.f = 0) :
    (S.map F).Exact ↔ IsZero (incomingCoefficientDefect S F) := by
  rw [exact_iff_isZero_homology]
  constructor
  · intro h
    exact IsZero.of_iso h (incomingCoefficientDefectHomologyIso S F hS hf).symm
  · intro h
    exact IsZero.of_iso h (incomingCoefficientDefectHomologyIso S F hS hf)

/-- **Actual outgoing-zero mapped exactness is vanishing of its native defect object.**

For the same categories and zero-preserving coefficient, with actual S.Exact and S.g=0,
\[
 (S.\mathrm{map}\,F).\mathrm{Exact}\iff\mathrm{IsZero}(D_R(S,F)).
\]
The defect is the actual native kernel of the original cokernel comparison.

Source: native exact_iff_isZero_homology and outgoingCoefficientDefectHomologyIso. -/
lemma map_exact_iff_outgoingCoefficientDefect_isZero
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hg : S.g = 0) :
    (S.map F).Exact ↔ IsZero (outgoingCoefficientDefect S F) := by
  rw [exact_iff_isZero_homology]
  constructor
  · intro h
    exact IsZero.of_iso h (outgoingCoefficientDefectHomologyIso S F hS hg).symm
  · intro h
    exact IsZero.of_iso h (outgoingCoefficientDefectHomologyIso S F hS hg)

end CategoryTheory.ShortComplex

