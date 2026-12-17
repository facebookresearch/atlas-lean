/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Homology defects under individual kernel and cokernel preservation

For a short complex \(S=(X\xrightarrow fY\xrightarrow gZ)\) in an abelian
category, let \(e:\operatorname{coker}f\to Z\) be the original cokernel
descent and \(r:X\to\ker g\) the original kernel lift. If \(S\) is exact,
\(e\) is monic and \(r\) is epic.

A zero-preserving coefficient functor \(F:C\to D\) that preserves the
individual cokernel of \(f\) gives
\(H(FS)\cong\ker(F e)\). Preservation of the individual kernel of \(g\)
dually gives \(H(FS)\cong\operatorname{coker}(F r)\).
Consequently, the mapped short complex is exact precisely when the indicated
mapped original morphism is monic or epic, respectively.

The native homology-data and kernel/cokernel comparison constructions supply
the maps. The complex, its original arrows and its coefficient functor remain
fixed throughout each comparison.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The original cokernel descent.** For \(S=(f,g)\), this is
\(e:\operatorname{coker}f\to S.X_3\), with \(e\circ\pi_f=g\).
It is the native descent of the original second arrow.

Source: derived here. -/
abbrev coefficientSourceDescent (S : ShortComplex C) : cokernel S.f ⟶ S.X₃ :=
  cokernel.desc S.f S.g S.zero

/-- **The original kernel lift.** For \(S=(f,g)\), this is
\(r:S.X_1\to\ker g\), with \(\iota_g\circ r=f\).
It is the native lift of the original first arrow.

Source: derived here. -/
abbrev coefficientSourceLift (S : ShortComplex C) : S.X₁ ⟶ kernel S.g :=
  kernel.lift S.g S.f S.zero

/-- **The preserved cokernel gives its original comparison iso.** Let
\(F:C\to D\) preserve zero morphisms and the individual cokernel diagram of
\(S.f\). The native comparison gives
\(\operatorname{coker}(Ff)\cong F(\operatorname{coker}f)\).

Source: derived here. -/
def coefficientCokernelIso (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesColimit (parallelPair S.f 0) F] :
    cokernel (F.map S.f) ≅ F.obj (cokernel S.f) :=
  asIso (cokernelComparison S.f F)

/-- **The cokernel comparison retains the original second arrow.** Under
individual cokernel preservation, the comparison followed by \(Fe\) is the
native descent of \(Fg\) through \(\pi_{Ff}\).

Source: derived here. -/
theorem coefficientCokernelIso_descent (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesColimit (parallelPair S.f 0) F] :
    (coefficientCokernelIso S F).hom ≫ F.map (coefficientSourceDescent S) =
      cokernel.desc (F.map S.f) (F.map S.g) (S.map F).zero :=
  cokernelComparison_map_desc S.f F S.zero

/-- **The preserved kernel gives the reversed original comparison iso.**
Let \(F\) preserve zero morphisms and the individual kernel diagram of \(S.g\).
The inverse native preservation comparison gives
\(\ker(Fg)\cong F(\ker g)\).

Source: derived here. -/
def coefficientKernelIso (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesLimit (parallelPair S.g 0) F] :
    kernel (F.map S.g) ≅ F.obj (kernel S.g) :=
  (PreservesKernel.iso F S.g).symm

/-- **The kernel comparison retains the original first arrow.** Under
individual kernel preservation, the native lift of \(Ff\), followed by the
reversed kernel comparison, is \(Fr\).

Source: derived here. -/
theorem coefficientKernelIso_lift (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesLimit (parallelPair S.g 0) F] :
    kernel.lift (F.map S.g) (F.map S.f) (S.map F).zero ≫
        (coefficientKernelIso S F).hom =
      F.map (coefficientSourceLift S) := by
  apply (cancel_mono (PreservesKernel.iso F S.g).hom).mp
  rw [coefficientKernelIso, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    PreservesKernel.iso_hom]
  exact (map_lift_kernelComparison S.g F S.zero).symm

/-- **The inverse kernel comparison is the original native comparison.**
For the individually preserved kernel of \(S.g\), the inverse of
\(\ker(Fg)\cong F(\ker g)\) is the original native kernel comparison.

Source: derived here. -/
theorem coefficientKernelIso_inv (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesLimit (parallelPair S.g 0) F] :
    (coefficientKernelIso S F).inv = kernelComparison S.g F :=
  PreservesKernel.iso_hom F S.g

/-- **The preserved cokernel transports the two actual kernel models.**
If \(F\) preserves the individual cokernel of \(S.f\), its original comparison
induces
\(\ker(\operatorname{desc}_{Ff}(Fg))\cong\ker(F e)\).
Both maps to \(F(S.X_3)\) are the actual descents of the original second arrow.

Source: derived here. -/
def coefficientRightKernelIso (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesColimit (parallelPair S.f 0) F] :
    kernel (coefficientSourceDescent (S.map F)) ≅
      kernel (F.map (coefficientSourceDescent S)) :=
  kernel.mapIso _ _ (coefficientCokernelIso S F) (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id] using
      (coefficientCokernelIso_descent S F).symm)

/-- **The kernel-model comparison preserves the original inclusion square.**
For the individually preserved cokernel of \(S.f\), the forward kernel
isomorphism composes with \(\iota_{Fe}\) to
\(c_F\circ\iota_{\operatorname{desc}_{Ff}(Fg)}\).

Source: derived here. -/
@[reassoc]
theorem coefficientRightKernelIso_ι (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesColimit (parallelPair S.f 0) F] :
    (coefficientRightKernelIso S F).hom ≫ kernel.ι (F.map (coefficientSourceDescent S)) =
      kernel.ι (coefficientSourceDescent (S.map F)) ≫ (coefficientCokernelIso S F).hom :=
  kernel.lift_ι _ _ _

/-- **The preserved kernel transports the two actual cokernel models.**
If \(F\) preserves the individual kernel of \(S.g\), its inverse native
comparison induces
\(\operatorname{coker}(\operatorname{lift}_{Fg}(Ff))
 \cong\operatorname{coker}(F r)\).

Source: derived here. -/
def coefficientLeftCokernelIso (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesLimit (parallelPair S.g 0) F] :
    cokernel (coefficientSourceLift (S.map F)) ≅
      cokernel (F.map (coefficientSourceLift S)) :=
  cokernel.mapIso _ _ (Iso.refl _) (coefficientKernelIso S F)
    (by simpa only [Iso.refl_hom, Category.id_comp] using
      coefficientKernelIso_lift S F)

/-- **The cokernel-model comparison preserves the original projection square.**
For the individually preserved kernel of \(S.g\), the map from the native
mapped-lift cokernel to \(\operatorname{coker}(Fr)\) sends its projection to
the original inverse kernel comparison followed by \(\pi_{Fr}\).

Source: derived here. -/
@[reassoc]
theorem coefficientLeftCokernelIso_π (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesLimit (parallelPair S.g 0) F] :
    cokernel.π (coefficientSourceLift (S.map F)) ≫ (coefficientLeftCokernelIso S F).hom =
      (coefficientKernelIso S F).hom ≫ cokernel.π (F.map (coefficientSourceLift S)) :=
  cokernel.π_desc _ _ _

/-- **Mapped homology is the kernel of the mapped original descent.** For
any short complex \(S\), if zero-preserving \(F\) preserves the individual
cokernel of \(S.f\), then
\(H(S\circ F)\cong\ker(F e)\), where \(e\) is the original cokernel descent.
The construction uses the native right-homology model and the actual
preservation comparison.

Source: derived here. -/
def mappedHomologyKernelDefectIso (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesColimit (parallelPair S.f 0) F] :
    (S.map F).homology ≅ kernel (F.map (coefficientSourceDescent S)) :=
  (RightHomologyData.ofHasCokernelOfHasKernel (S.map F)).homologyIso ≪≫
    coefficientRightKernelIso S F

/-- **Mapped homology is the cokernel of the mapped original lift.** If
zero-preserving \(F\) preserves the individual kernel of \(S.g\), then
\(H(S\circ F)\cong\operatorname{coker}(F r)\). The native left-homology model
and the inverse actual kernel comparison supply the map.

Source: derived here. -/
def mappedHomologyCokernelDefectIso (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesLimit (parallelPair S.g 0) F] :
    (S.map F).homology ≅ cokernel (F.map (coefficientSourceLift S)) :=
  (LeftHomologyData.ofHasKernelOfHasCokernel (S.map F)).homologyIso ≪≫
    coefficientLeftCokernelIso S F

/-- **Individual cokernel preservation detects mapped exactness on the original descent.**
For a zero-preserving \(F\) that preserves the cokernel of \(S.f\),
\(S\circ F\) is exact exactly when \(Fe\) is monic. Exact \(S\) makes \(e\)
an actual original monomorphism, whose preservation is being tested.

Source: derived here. -/
theorem mapped_exact_iff_mono_sourceDescent (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesColimit (parallelPair S.f 0) F] :
    (S.map F).Exact ↔ Mono (F.map (coefficientSourceDescent S)) := by
  rw [(S.map F).exact_iff_mono_cokernel_desc]
  constructor
  · intro h
    letI := h
    have heq : F.map (coefficientSourceDescent S) =
        (coefficientCokernelIso S F).inv ≫
          cokernel.desc (F.map S.f) (F.map S.g) (S.map F).zero := by
      rw [← coefficientCokernelIso_descent S F, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]
    rw [heq]
    infer_instance
  · intro h
    letI := h
    rw [← coefficientCokernelIso_descent S F]
    infer_instance

/-- **Individual kernel preservation detects mapped exactness on the original lift.**
For zero-preserving \(F\) that preserves the kernel of \(S.g\),
\(S\circ F\) is exact exactly when \(Fr\) is epic. Exact \(S\) makes \(r\)
an actual original epimorphism.

Source: derived here. -/
theorem mapped_exact_iff_epi_sourceLift (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesLimit (parallelPair S.g 0) F] :
    (S.map F).Exact ↔ Epi (F.map (coefficientSourceLift S)) := by
  rw [(S.map F).exact_iff_epi_kernel_lift]
  constructor
  · intro h
    letI := h
    rw [← coefficientKernelIso_lift S F]
    infer_instance
  · intro h
    letI := h
    have heq : kernel.lift (F.map S.g) (F.map S.f) (S.map F).zero =
        F.map (coefficientSourceLift S) ≫ (coefficientKernelIso S F).inv := by
      rw [← coefficientKernelIso_lift S F, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [heq]
    infer_instance

end CategoryTheory.ShortComplex
