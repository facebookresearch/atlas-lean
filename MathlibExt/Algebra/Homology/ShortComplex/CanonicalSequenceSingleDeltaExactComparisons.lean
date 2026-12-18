/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ExactArrowSequenceTransport
public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaExactChartTransport

/-!
# Native intrinsic δ through exact kernel and cokernel comparisons

An actual additive exact functor E:C→D maps the original canonical kernel
or cokernel short exact sequence. The existing exact sequence isomorphism
identifies this mapped sequence with the canonical one for E(f). Native
single-triangle naturality gives explicit δ formulas through preservesKernel
and preservesCokernel, retaining the original positive shift and all comparison
orientations. No extension-class or triangle construction is duplicated.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD tD tC

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{tD} D]
  (E : C ⥤ D) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]

/-- **An exact kernel comparison carries the actual mapped intrinsic δ to the canonical one.**
For f:X→Y epic in abelian C, the mapped original kernel SES and the canonical
kernel SES of E(f) are genuinely short exact. The existing sequence iso has
first component kernelComparison f E and identity third component. Therefore
δmapped;single(kernelComparison)[1]=δcanonical, with the native +1 shift.

Source: derived here.
-/
theorem kernelSequence_singleDelta_exact_comparison {X Y : C}
    (f : X ⟶ Y) [Epi f] :
    ((kernelSequence_shortExact f).map_of_exact E).singleδ ≫
        ((singleFunctor D 0).map (kernelComparison f E))⟦(1 : ℤ)⟧' =
      (kernelSequence_shortExact (E.map f)).singleδ := by
  have hn := (((kernelSequence_shortExact f).map_of_exact E).singleTriangle.map
    (kernelSequence_shortExact (E.map f)) (kernelSequenceExactIso E f).hom).comm₃.symm
  simpa only [kernelSequenceExactIso, ShortComplex.isoMk_hom_τ₁,
    ShortComplex.isoMk_hom_τ₃, PreservesKernel.iso_hom, Iso.refl_hom,
    Functor.map_id, Category.id_comp] using hn

/-- **An exact cokernel comparison carries the canonical intrinsic δ to the mapped one.**
For f:X→Y monic in abelian C, the existing exact sequence iso has identity
first component and preservesCokernel.iso.hom at the quotient source. Thus
single(cokernelIso.hom);δcanonical=δmapped for the genuine original mapped
cokernel SES. The source comparison is unshifted and its orientation is explicit.

Source: derived here.
-/
theorem cokernelSequence_singleDelta_exact_comparison {X Y : C}
    (f : X ⟶ Y) [Mono f] :
    (singleFunctor D 0).map (PreservesCokernel.iso E f).hom ≫
        (cokernelSequence_shortExact (E.map f)).singleδ =
      ((cokernelSequence_shortExact f).map_of_exact E).singleδ := by
  have hn := (((cokernelSequence_shortExact f).map_of_exact E).singleTriangle.map
    (cokernelSequence_shortExact (E.map f)) (cokernelSequenceExactIso E f).hom).comm₃
  simpa only [cokernelSequenceExactIso, ShortComplex.isoMk_hom_τ₁,
    ShortComplex.isoMk_hom_τ₃, Iso.refl_hom, Functor.map_id,
    Category.comp_id] using hn

/-- **The preservesKernel inverse recovers the intrinsic δ of the mapped original SES.**
For epic f and exact E, cancel the actual shifted kernel comparison in the
preceding formula. The mapped δ equals the canonical δ followed by
single((preservesKernel.iso E f).inv)[1], using the same original kernel SES.

Source: derived here.
-/
theorem kernelSequence_singleDelta_exact_inverse {X Y : C}
    (f : X ⟶ Y) [Epi f] :
    ((kernelSequence_shortExact f).map_of_exact E).singleδ =
      (kernelSequence_shortExact (E.map f)).singleδ ≫
        ((singleFunctor D 0).map (PreservesKernel.iso E f).inv)⟦(1 : ℤ)⟧' := by
  rw [← kernelSequence_singleDelta_exact_comparison E f]
  simp [Category.assoc, ← Functor.map_comp, ← PreservesKernel.iso_hom]

/-- **The preservesCokernel inverse recovers the canonical δ from the mapped original SES.**
For monic f and exact E, precompose the mapped δ by the unshifted actual
cokernel comparison inverse. This recovers the canonical δ for E(f),
without replacing the original mapped short exact sequence or sign convention.

Source: derived here.
-/
theorem cokernelSequence_singleDelta_exact_inverse {X Y : C}
    (f : X ⟶ Y) [Mono f] :
    (cokernelSequence_shortExact (E.map f)).singleδ =
      (singleFunctor D 0).map (PreservesCokernel.iso E f).inv ≫
        ((cokernelSequence_shortExact f).map_of_exact E).singleδ := by
  rw [← cokernelSequence_singleDelta_exact_comparison E f]
  simp [← Category.assoc, ← Functor.map_comp]

section NativeDerivedTransport

variable [HasDerivedCategory.{tC} C]

/-- **Native derived transport followed by the exact kernel comparison is canonical δ.**
For epic f, transport its original intrinsic δ through E.mapDerivedCategory
with the native source single inverse and shifted target single hom. Then
postcompose by single(kernelComparison)[1]. The exact kernel comparison
formula gives the canonical kernel δ for E(f), preserving every native factor.

Source: derived here.
-/
theorem kernelSequence_singleDelta_native_exact {X Y : C} (f : X ⟶ Y) [Epi f] :
    ((E.mapDerivedCategorySingleFunctor 0).inv.app Y ≫
      ShiftedHom.map (kernelSequence_shortExact f).singleδ E.mapDerivedCategory ≫
        ((E.mapDerivedCategorySingleFunctor 0).hom.app (kernel f))⟦(1 : ℤ)⟧') ≫
      ((singleFunctor D 0).map (kernelComparison f E))⟦(1 : ℤ)⟧' =
        (kernelSequence_shortExact (E.map f)).singleδ := by
  rw [(kernelSequence_shortExact f).mapShiftedHom_singleδ' E]
  exact kernelSequence_singleDelta_exact_comparison E f

/-- **Native derived transport through the exact cokernel inverse is canonical δ.**
For monic f, the native exact transport of its original cokernel δ uses the
unshifted source single inverse and shifted target hom. Precompose that
expression with single(preservesCokernel.inv) to obtain the canonical δ of E(f).
No omission of commShift or insertion of a minus sign is made.

Source: derived here.
-/
theorem cokernelSequence_singleDelta_native_exact {X Y : C} (f : X ⟶ Y) [Mono f] :
    (singleFunctor D 0).map (PreservesCokernel.iso E f).inv ≫
      ((E.mapDerivedCategorySingleFunctor 0).inv.app (cokernel f) ≫
        ShiftedHom.map (cokernelSequence_shortExact f).singleδ E.mapDerivedCategory ≫
          ((E.mapDerivedCategorySingleFunctor 0).hom.app X)⟦(1 : ℤ)⟧') =
      (cokernelSequence_shortExact (E.map f)).singleδ := by
  rw [(cokernelSequence_shortExact f).mapShiftedHom_singleδ' E]
  exact (cokernelSequence_singleDelta_exact_inverse E f).symm

end NativeDerivedTransport

end CategoryTheory.ShortComplex
