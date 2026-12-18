/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Native coefficient defects for actual one-zero exact short complexes

Let C,D be abelian with independent object and morphism universes,
F : C ⥤ D preserve zero morphisms and S : ShortComplex C be actually exact.
For an incoming-zero source S.f=0, the native kernelComparison(S.g,F)
has zero source. Its cokernel is the incoming coefficient defect. For an
outgoing-zero source S.g=0, the native cokernelComparison(S.f,F) has zero
target and its kernel is the outgoing coefficient defect.

These are actual native comparison morphisms and kernel/cokernel objects.
No preserved diagram, expected isomorphism, coefficient exactness or
homology-preservation hypothesis is assumed.

Source: native comparison morphisms and the original one-zero exactness interfaces.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The incoming coefficient defect is the actual cokernel of the native kernel comparison.**

For C,D abelian, zero-preserving F : C ⥤ D and S : ShortComplex C, define
\[
 D_L(S,F)=\operatorname{coker}(\operatorname{kernelComparison}(S.g,F)).
\]
The object is defined before any preservation or exactness hypothesis.

Source: native kernelComparison and cokernel. -/
noncomputable def incomingCoefficientDefect
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms] : D :=
  cokernel (kernelComparison S.g F)

/-- **The outgoing coefficient defect is the actual kernel of the native cokernel comparison.**

For the same categories, coefficient and source short complex, define
\[
 D_R(S,F)=\ker(\operatorname{cokernelComparison}(S.f,F)).
\]
The actual comparison direction is coker(F.map S.f)→F(coker S.f).

Source: native cokernelComparison and kernel. -/
noncomputable def outgoingCoefficientDefect
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms] : D :=
  kernel (cokernelComparison S.f F)

/-- **Actual exact incoming-zero source data make the native kernel comparison a zero arrow.**

For C,D,F,S with actual S.Exact and S.f=0,
\[
 \operatorname{kernelComparison}(S.g,F)=0.
\]
Its source F(kernel S.g) is zero because the original S.g is monic.

Source: native exact_iff_mono and isZero_kernel_of_mono. -/
lemma incomingCoefficientComparison_eq_zero
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hf : S.f = 0) : kernelComparison S.g F = 0 := by
  letI : Mono S.g := (S.exact_iff_mono hf).mp hS
  exact (Functor.map_isZero F (isZero_kernel_of_mono S.g)).eq_of_src _ _

/-- **Actual exact outgoing-zero source data make the native cokernel comparison a zero arrow.**

For C,D,F,S with actual S.Exact and S.g=0,
\[
 \operatorname{cokernelComparison}(S.f,F)=0.
\]
Its target F(cokernel S.f) is zero because the original S.f is epic.

Source: native exact_iff_epi and isZero_cokernel_of_epi. -/
lemma outgoingCoefficientComparison_eq_zero
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hg : S.g = 0) : cokernelComparison S.f F = 0 := by
  letI : Epi S.f := (S.exact_iff_epi hg).mp hS
  exact (Functor.map_isZero F (isZero_cokernel_of_epi S.f)).eq_of_tgt _ _

/-- **The actual incoming defect is the kernel of the coefficient source arrow.**

For C,D,F,S with actual S.Exact and S.f=0, the original zero comparison gives
\[
 D_L(S,F)\cong\ker(F(S.g)).
\]
The isomorphism is constructed from the native zero-arrow cokernel.

Source: incomingCoefficientComparison_eq_zero, cokernelIsoOfEq and cokernelZeroIsoTarget. -/
noncomputable def incomingCoefficientDefectTargetIso
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hf : S.f = 0) :
    incomingCoefficientDefect S F ≅ kernel (F.map S.g) :=
  cokernelIsoOfEq (incomingCoefficientComparison_eq_zero S F hS hf) ≪≫
    cokernelZeroIsoTarget

/-- **The actual outgoing defect is the cokernel of the coefficient source arrow.**

For C,D,F,S with actual S.Exact and S.g=0,
\[
 D_R(S,F)\cong\operatorname{coker}(F(S.f)).
\]
The native zero-arrow kernel constructs this actual object comparison.

Source: outgoingCoefficientComparison_eq_zero, kernelIsoOfEq and kernelZeroIsoSource. -/
noncomputable def outgoingCoefficientDefectSourceIso
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hg : S.g = 0) :
    outgoingCoefficientDefect S F ≅ cokernel (F.map S.f) :=
  kernelIsoOfEq (outgoingCoefficientComparison_eq_zero S F hS hg) ≪≫ kernelZeroIsoSource

/-- **The incoming-defect comparison preserves its actual quotient projection.**

For the same actual incoming-zero exact data, the native comparison projection obeys
\[
 \pi_{D_L}\,(D_L\to\ker(Fg)).\mathrm{hom}=1_{\ker(Fg)}.
\]
The projection is that of the original kernelComparison(S.g,F).

Source: native π_comp_cokernelIsoOfEq_hom and cokernelZeroIsoTarget_inv. -/
lemma incomingCoefficientDefectTargetIso_π_hom
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hf : S.f = 0) :
    cokernel.π (kernelComparison S.g F) ≫
      (incomingCoefficientDefectTargetIso S F hS hf).hom = 𝟙 _ := by
  let e := cokernelZeroIsoTarget (X := F.obj (kernel S.g)) (Y := kernel (F.map S.g))
  change cokernel.π _ ≫ ((cokernelIsoOfEq _).hom ≫ e.hom) = _
  rw [← Category.assoc, π_comp_cokernelIsoOfEq_hom]
  change e.inv ≫ e.hom = 𝟙 _
  exact e.inv_hom_id

/-- **The outgoing-defect comparison is its actual native kernel inclusion.**

For the same actual outgoing-zero exact data,
\[
 (D_R\to\operatorname{coker}(Ff)).\mathrm{hom}=\iota_{D_R}.
\]
The inclusion is the native kernel of cokernelComparison(S.f,F).

Source: native kernelZeroIsoSource_hom and kernelIsoOfEq_hom_comp_ι. -/
lemma outgoingCoefficientDefectSourceIso_hom
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hg : S.g = 0) :
    (outgoingCoefficientDefectSourceIso S F hS hg).hom =
      kernel.ι (cokernelComparison S.f F) := by
  change (kernelIsoOfEq _).hom ≫ kernelZeroIsoSource.hom = _
  rw [kernelZeroIsoSource_hom, kernelIsoOfEq_hom_comp_ι]

end CategoryTheory.ShortComplex

