/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MappedCoefficientDefectNaturality

/-!
# Category transport of coefficient homology-defect comparisons

For the same original short complex \(S=(f,g)\), an actual natural
isomorphism \(\tau:F\cong G\) induces native isomorphisms between
\(\ker(Fe)\) and \(\ker(Ge)\), and between
\(\operatorname{coker}(Fr)\) and \(\operatorname{coker}(Gr)\).
Their maps are the original coefficient defect maps.

When the individual cokernels of \(f\), or the individual kernels of \(g\),
are preserved, the actual native homology isomorphism of
\(S.\operatorname{mapNatIso}(\tau)\) is conjugate to these original defect
isomorphisms. Every comparison concerns the same original \(S\) and the
given coefficient isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **An actual coefficient isomorphism transports the right-defect kernel.**
For zero-preserving \(F,G\), \(\tau:F\cong G\), and original \(S\), the native
kernel-map isomorphism gives \(\ker(Fe)\cong\ker(Ge)\).
Its endpoints are the given coefficient isomorphism components.

Source: derived here. -/
def rightDefectCoefficientIso (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ≅ G) :
    kernel (F.map (coefficientSourceDescent S)) ≅
      kernel (G.map (coefficientSourceDescent S)) :=
  kernel.mapIso _ _ (τ.app (cokernel S.f)) (τ.app S.X₃)
    (τ.hom.naturality (coefficientSourceDescent S))

/-- **The right-defect isomorphism has the original coefficient forward map.**
For the same \(S,F,G,\tau\), its forward map is the actual native defect map
of \(\tau.\mathrm{hom}\).

Source: derived here. -/
theorem rightDefectCoefficientIso_hom (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ≅ G) :
    (rightDefectCoefficientIso S F G τ).hom = rightDefectCoefficientMap S F G τ.hom :=
  rfl

/-- **The right-defect isomorphism has the original coefficient inverse map.**
Its inverse is the actual native defect map of \(\tau.\mathrm{inv}\), using
the same original cokernel descent of \(S\).

Source: derived here. -/
theorem rightDefectCoefficientIso_inv (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ≅ G) :
    (rightDefectCoefficientIso S F G τ).inv = rightDefectCoefficientMap S G F τ.inv := by
  apply (cancel_mono (kernel.ι (F.map (coefficientSourceDescent S)))).mp
  change kernel.map _ _ (τ.app (cokernel S.f)).inv (τ.app S.X₃).inv _ ≫ kernel.ι _ =
    rightDefectCoefficientMap S G F τ.inv ≫ kernel.ι _
  rw [kernel.lift_ι, rightDefectCoefficientMap_ι]
  rfl

/-- **An actual coefficient isomorphism transports the left-defect cokernel.**
For zero-preserving \(F,G\), \(\tau:F\cong G\), and original \(S\), the native
cokernel-map isomorphism gives \(\operatorname{coker}(Fr)\cong
\operatorname{coker}(Gr)\) from the original endpoint components.

Source: derived here. -/
def leftDefectCoefficientIso (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ≅ G) :
    cokernel (F.map (coefficientSourceLift S)) ≅
      cokernel (G.map (coefficientSourceLift S)) :=
  cokernel.mapIso _ _ (τ.app S.X₁) (τ.app (kernel S.g))
    (τ.hom.naturality (coefficientSourceLift S))

/-- **The left-defect isomorphism has the original coefficient forward map.**
For the same \(S,F,G,\tau\), its forward map equals the actual native defect
map of \(\tau.\mathrm{hom}\).

Source: derived here. -/
theorem leftDefectCoefficientIso_hom (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ≅ G) :
    (leftDefectCoefficientIso S F G τ).hom = leftDefectCoefficientMap S F G τ.hom :=
  rfl

/-- **The left-defect isomorphism has the original coefficient inverse map.**
Its inverse equals the native defect map of \(\tau.\mathrm{inv}\) on the
same original kernel lift of \(S\).

Source: derived here. -/
theorem leftDefectCoefficientIso_inv (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ≅ G) :
    (leftDefectCoefficientIso S F G τ).inv = leftDefectCoefficientMap S G F τ.inv := by
  apply (cancel_epi (cokernel.π (G.map (coefficientSourceLift S)))).mp
  change cokernel.π _ ≫ cokernel.map _ _ (τ.app S.X₁).inv (τ.app (kernel S.g)).inv _ =
    cokernel.π _ ≫ leftDefectCoefficientMap S G F τ.inv
  rw [cokernel.π_desc, leftDefectCoefficientMap_π]
  rfl

/-- **The actual homology isomorphism is the right-defect category transport.**
If \(F,G\) preserve the individual cokernel of \(S.f\), conjugating the
native homology isomorphism of \(S.\operatorname{mapNatIso}(\tau)\) by the
two actual kernel-defect comparisons gives the original coefficient defect iso.

Source: derived here. -/
theorem mappedHomologyKernelDefectIso_transport (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ≅ G)
    [PreservesColimit (parallelPair S.f 0) F] [PreservesColimit (parallelPair S.f 0) G] :
    (mappedHomologyKernelDefectIso S F).symm ≪≫ homologyMapIso (S.mapNatIso τ) ≪≫
        mappedHomologyKernelDefectIso S G =
      rightDefectCoefficientIso S F G τ := by
  apply Iso.ext
  change (mappedHomologyKernelDefectIso S F).inv ≫
      (homologyMap (S.mapNatTrans τ.hom) ≫ (mappedHomologyKernelDefectIso S G).hom) =
    rightDefectCoefficientMap S F G τ.hom
  rw [mappedHomologyKernelDefectIso_hom_naturality, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- **The actual homology isomorphism is the left-defect category transport.**
Under individual kernel preservation of \(S.g\), the same conjugation of
the native homology isomorphism gives the original coefficient cokernel-defect iso.

Source: derived here. -/
theorem mappedHomologyCokernelDefectIso_transport (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ≅ G)
    [PreservesLimit (parallelPair S.g 0) F] [PreservesLimit (parallelPair S.g 0) G] :
    (mappedHomologyCokernelDefectIso S F).symm ≪≫ homologyMapIso (S.mapNatIso τ) ≪≫
        mappedHomologyCokernelDefectIso S G =
      leftDefectCoefficientIso S F G τ := by
  apply Iso.ext
  change (mappedHomologyCokernelDefectIso S F).inv ≫
      (homologyMap (S.mapNatTrans τ.hom) ≫ (mappedHomologyCokernelDefectIso S G).hom) =
    leftDefectCoefficientMap S F G τ.hom
  rw [mappedHomologyCokernelDefectIso_hom_naturality, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

end CategoryTheory.ShortComplex
