/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MappedCoefficientDefectModels

/-!
# Naturality of the actual coefficient homology-defect models

Let \(S=(f,g)\) be an original short complex, \(e:\operatorname{coker}f\to Z\)
its cokernel descent and \(r:X\to\ker g\) its kernel lift.
A transformation \(\tau:F\to G\) between zero-preserving coefficient functors
induces actual maps \(\ker(Fe)\to\ker(Ge)\) and
\(\operatorname{coker}(Fr)\to\operatorname{coker}(Gr)\).

When the individual cokernels of \(f\), or the individual kernels of \(g\),
are preserved, these maps commute with the native homology map of
\(S.\operatorname{mapNatTrans}(\tau)\). Both forward and inverse comparison
squares retain that same original short complex. The proof uses the actual
maps on native right and left homology data.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The original short-complex map induces the native cokernel map.**
For \(\phi:S\to T\), its first two components induce
\(\operatorname{coker}(S.f)\to\operatorname{coker}(T.f)\).
The original first commuting square supplies the morphism.

Source: derived here. -/
def defectCokernelMap {S T : ShortComplex C} (φ : S ⟶ T) :
    cokernel S.f ⟶ cokernel T.f :=
  cokernel.map S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm

/-- **The native cokernel map preserves its original projection square.**
For \(\phi:S\to T\), \(\pi_{T.f}\circ\phi_2
=c_\phi\circ\pi_{S.f}\).

Source: derived here. -/
@[reassoc]
theorem defectCokernelMap_π {S T : ShortComplex C} (φ : S ⟶ T) :
    cokernel.π S.f ≫ defectCokernelMap φ = φ.τ₂ ≫ cokernel.π T.f :=
  cokernel.π_desc _ _ _

/-- **The original cokernel descents commute with the native map.**
For \(\phi:S\to T\), the original second commuting square gives
\(e_T\circ c_\phi=\phi_3\circ e_S\).

Source: derived here. -/
theorem defectCokernelMap_descent {S T : ShortComplex C} (φ : S ⟶ T) :
    defectCokernelMap φ ≫ coefficientSourceDescent T =
      coefficientSourceDescent S ≫ φ.τ₃ :=
  cokernel.map_desc S.f S.g S.zero T.f T.g T.zero
    φ.τ₁ φ.τ₂ φ.τ₃ φ.comm₁₂.symm φ.comm₂₃.symm

/-- **The original short-complex map induces the native kernel map.**
For \(\phi:S\to T\), its last two components give
\(\ker(S.g)\to\ker(T.g)\) through the original second commuting square.

Source: derived here. -/
def defectKernelMap {S T : ShortComplex C} (φ : S ⟶ T) :
    kernel S.g ⟶ kernel T.g :=
  kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm

/-- **The native kernel map preserves its original inclusion square.**
For \(\phi:S\to T\), \(\iota_{T.g}\circ k_\phi
=\phi_2\circ\iota_{S.g}\).

Source: derived here. -/
@[reassoc]
theorem defectKernelMap_ι {S T : ShortComplex C} (φ : S ⟶ T) :
    defectKernelMap φ ≫ kernel.ι T.g = kernel.ι S.g ≫ φ.τ₂ :=
  kernel.lift_ι _ _ _

/-- **The original kernel lifts commute with the native map.** For
\(\phi:S\to T\), \(k_\phi\circ r_S=r_T\circ\phi_1\).
Both original commuting squares enter this native lift identity.

Source: derived here. -/
theorem defectKernelMap_lift {S T : ShortComplex C} (φ : S ⟶ T) :
    coefficientSourceLift S ≫ defectKernelMap φ = φ.τ₁ ≫ coefficientSourceLift T :=
  kernel.lift_map S.f S.g S.zero T.f T.g T.zero
    φ.τ₁ φ.τ₂ φ.τ₃ φ.comm₁₂.symm φ.comm₂₃.symm

private def rightKernelModelMap {S T : ShortComplex C} (φ : S ⟶ T) :
    kernel (coefficientSourceDescent S) ⟶ kernel (coefficientSourceDescent T) :=
  kernel.map _ _ (defectCokernelMap φ) φ.τ₃ (defectCokernelMap_descent φ).symm

private theorem rightKernelModelMap_ι {S T : ShortComplex C} (φ : S ⟶ T) :
    rightKernelModelMap φ ≫ kernel.ι (coefficientSourceDescent T) =
      kernel.ι (coefficientSourceDescent S) ≫ defectCokernelMap φ :=
  kernel.lift_ι _ _ _

private def leftCokernelModelMap {S T : ShortComplex C} (φ : S ⟶ T) :
    cokernel (coefficientSourceLift S) ⟶ cokernel (coefficientSourceLift T) :=
  cokernel.map _ _ φ.τ₁ (defectKernelMap φ) (defectKernelMap_lift φ)

private theorem leftCokernelModelMap_π {S T : ShortComplex C} (φ : S ⟶ T) :
    cokernel.π (coefficientSourceLift S) ≫ leftCokernelModelMap φ =
      defectKernelMap φ ≫ cokernel.π (coefficientSourceLift T) :=
  cokernel.π_desc _ _ _

private def rightNativeModelMapData {S T : ShortComplex C} (φ : S ⟶ T) :
    RightHomologyMapData φ (RightHomologyData.ofHasCokernelOfHasKernel S)
      (RightHomologyData.ofHasCokernelOfHasKernel T) where
  φQ := defectCokernelMap φ
  φH := rightKernelModelMap φ
  commp := defectCokernelMap_π φ
  commg' := defectCokernelMap_descent φ
  commι := rightKernelModelMap_ι φ

private def leftNativeModelMapData {S T : ShortComplex C} (φ : S ⟶ T) :
    LeftHomologyMapData φ (LeftHomologyData.ofHasKernelOfHasCokernel S)
      (LeftHomologyData.ofHasKernelOfHasCokernel T) where
  φK := defectKernelMap φ
  φH := leftCokernelModelMap φ
  commi := defectKernelMap_ι φ
  commf' := defectKernelMap_lift φ
  commπ := leftCokernelModelMap_π φ

private theorem coefficientCokernelIso_naturality (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    [PreservesColimit (parallelPair S.f 0) F] [PreservesColimit (parallelPair S.f 0) G] :
    defectCokernelMap (S.mapNatTrans τ) ≫ (coefficientCokernelIso S G).hom =
      (coefficientCokernelIso S F).hom ≫ τ.app (cokernel S.f) := by
  apply (cancel_epi (cokernel.π (F.map S.f))).mp
  rw [← Category.assoc, defectCokernelMap_π, Category.assoc,
    π_comp_cokernelComparison, ← Category.assoc, π_comp_cokernelComparison]
  exact (τ.naturality (cokernel.π S.f)).symm

private theorem coefficientKernelIso_naturality (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    [PreservesLimit (parallelPair S.g 0) F] [PreservesLimit (parallelPair S.g 0) G] :
    defectKernelMap (S.mapNatTrans τ) ≫ (coefficientKernelIso S G).hom =
      (coefficientKernelIso S F).hom ≫ τ.app (kernel S.g) := by
  have h : (coefficientKernelIso S F).inv ≫ defectKernelMap (S.mapNatTrans τ) =
      τ.app (kernel S.g) ≫ (coefficientKernelIso S G).inv := by
    apply (cancel_mono (kernel.ι (G.map S.g))).mp
    rw [Category.assoc, defectKernelMap_ι, ← Category.assoc,
      coefficientKernelIso_inv, kernelComparison_comp_ι, Category.assoc,
      coefficientKernelIso_inv, kernelComparison_comp_ι]
    exact τ.naturality (kernel.ι S.g)
  apply (cancel_mono (coefficientKernelIso S G).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc,
    ← h, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- **The actual coefficient transformation maps the right defect kernel.**
For zero-preserving \(F,G:C\to D\), \(\tau:F\to G\), and the same original
short complex \(S\), naturality of \(e\) gives \(\ker(Fe)\to\ker(Ge)\).
No preservation hypothesis is needed to define this map.

Source: derived here. -/
def rightDefectCoefficientMap (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    kernel (F.map (coefficientSourceDescent S)) ⟶
      kernel (G.map (coefficientSourceDescent S)) :=
  kernel.map _ _ (τ.app (cokernel S.f)) (τ.app S.X₃)
    (τ.naturality (coefficientSourceDescent S))

/-- **The coefficient right-defect map has its original inclusion square.**
For the same \(S,F,G,\tau\), its composite with \(\iota_{Ge}\) is
\(\tau_{\operatorname{coker}f}\circ\iota_{Fe}\).

Source: derived here. -/
@[reassoc]
theorem rightDefectCoefficientMap_ι (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    rightDefectCoefficientMap S F G τ ≫ kernel.ι (G.map (coefficientSourceDescent S)) =
      kernel.ι (F.map (coefficientSourceDescent S)) ≫ τ.app (cokernel S.f) :=
  kernel.lift_ι _ _ _

/-- **The actual coefficient transformation maps the left defect cokernel.**
For the same original \(S\), zero-preserving \(F,G\), and \(\tau:F\to G\),
the naturality square of \(r\) gives
\(\operatorname{coker}(Fr)\to\operatorname{coker}(Gr)\).

Source: derived here. -/
def leftDefectCoefficientMap (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    cokernel (F.map (coefficientSourceLift S)) ⟶
      cokernel (G.map (coefficientSourceLift S)) :=
  cokernel.map _ _ (τ.app S.X₁) (τ.app (kernel S.g))
    (τ.naturality (coefficientSourceLift S))

/-- **The coefficient left-defect map has its original projection square.**
For the same \(S,F,G,\tau\), it sends \(\pi_{Fr}\) to
\(\pi_{Gr}\circ\tau_{\ker g}\).

Source: derived here. -/
@[reassoc]
theorem leftDefectCoefficientMap_π (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    cokernel.π (F.map (coefficientSourceLift S)) ≫ leftDefectCoefficientMap S F G τ =
      τ.app (kernel S.g) ≫ cokernel.π (G.map (coefficientSourceLift S)) :=
  cokernel.π_desc _ _ _

/-- **Identity coefficients act identically on the right-defect kernel.**
For the same original \(S\) and zero-preserving \(F\), the native defect map
of \(1_F\) is the identity of \(\ker(Fe)\).

Source: derived here. -/
theorem rightDefectCoefficientMap_id (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] :
    rightDefectCoefficientMap S F F (𝟙 F) =
      𝟙 (kernel (F.map (coefficientSourceDescent S))) := by
  apply (cancel_mono (kernel.ι (F.map (coefficientSourceDescent S)))).mp
  rw [rightDefectCoefficientMap_ι]
  change kernel.ι _ ≫ 𝟙 _ = 𝟙 _ ≫ kernel.ι _
  rw [Category.comp_id, Category.id_comp]

/-- **Coefficient composition acts by composition on right defects.**
For zero-preserving \(F,G,L\) and composable \(\tau,\sigma\), the native
right-defect kernel maps preserve the actual composition \(\sigma\circ\tau\).

Source: derived here. -/
theorem rightDefectCoefficientMap_comp (S : ShortComplex C) (F G L : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [L.PreservesZeroMorphisms]
    (τ : F ⟶ G) (σ : G ⟶ L) :
    rightDefectCoefficientMap S F G τ ≫ rightDefectCoefficientMap S G L σ =
      rightDefectCoefficientMap S F L (τ ≫ σ) := by
  apply (cancel_mono (kernel.ι (L.map (coefficientSourceDescent S)))).mp
  rw [Category.assoc, rightDefectCoefficientMap_ι, ← Category.assoc,
    rightDefectCoefficientMap_ι, Category.assoc, rightDefectCoefficientMap_ι]
  rfl

/-- **Identity coefficients act identically on the left-defect cokernel.**
For the same original \(S\) and zero-preserving \(F\), the native defect map
of \(1_F\) is the identity of \(\operatorname{coker}(Fr)\).

Source: derived here. -/
theorem leftDefectCoefficientMap_id (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] :
    leftDefectCoefficientMap S F F (𝟙 F) =
      𝟙 (cokernel (F.map (coefficientSourceLift S))) := by
  apply (cancel_epi (cokernel.π (F.map (coefficientSourceLift S)))).mp
  rw [leftDefectCoefficientMap_π]
  change 𝟙 _ ≫ cokernel.π _ = cokernel.π _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- **Coefficient composition acts by composition on left defects.**
The native cokernel maps for zero-preserving \(F,G,L\) preserve the actual
composition of coefficient transformations \(\tau,\sigma\).

Source: derived here. -/
theorem leftDefectCoefficientMap_comp (S : ShortComplex C) (F G L : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [L.PreservesZeroMorphisms]
    (τ : F ⟶ G) (σ : G ⟶ L) :
    leftDefectCoefficientMap S F G τ ≫ leftDefectCoefficientMap S G L σ =
      leftDefectCoefficientMap S F L (τ ≫ σ) := by
  apply (cancel_epi (cokernel.π (F.map (coefficientSourceLift S)))).mp
  rw [← Category.assoc, leftDefectCoefficientMap_π, Category.assoc,
    leftDefectCoefficientMap_π, leftDefectCoefficientMap_π, ← Category.assoc]
  rfl

private theorem coefficientRightKernelIso_naturality (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    [PreservesColimit (parallelPair S.f 0) F] [PreservesColimit (parallelPair S.f 0) G] :
    rightKernelModelMap (S.mapNatTrans τ) ≫ (coefficientRightKernelIso S G).hom =
      (coefficientRightKernelIso S F).hom ≫ rightDefectCoefficientMap S F G τ := by
  apply (cancel_mono (kernel.ι (G.map (coefficientSourceDescent S)))).mp
  calc
    (rightKernelModelMap (S.mapNatTrans τ) ≫ (coefficientRightKernelIso S G).hom) ≫
        kernel.ι (G.map (coefficientSourceDescent S)) =
        (kernel.ι (coefficientSourceDescent (S.map F)) ≫
          (coefficientCokernelIso S F).hom) ≫ τ.app (cokernel S.f) := by
      rw [Category.assoc, coefficientRightKernelIso_ι, ← Category.assoc,
        rightKernelModelMap_ι, Category.assoc, coefficientCokernelIso_naturality,
        ← Category.assoc]
    _ = ((coefficientRightKernelIso S F).hom ≫ rightDefectCoefficientMap S F G τ) ≫
        kernel.ι (G.map (coefficientSourceDescent S)) := by
      symm
      rw [Category.assoc, rightDefectCoefficientMap_ι, ← Category.assoc,
        coefficientRightKernelIso_ι]

private theorem coefficientLeftCokernelIso_naturality (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    [PreservesLimit (parallelPair S.g 0) F] [PreservesLimit (parallelPair S.g 0) G] :
    leftCokernelModelMap (S.mapNatTrans τ) ≫ (coefficientLeftCokernelIso S G).hom =
      (coefficientLeftCokernelIso S F).hom ≫ leftDefectCoefficientMap S F G τ := by
  apply (cancel_epi (cokernel.π (coefficientSourceLift (S.map F)))).mp
  calc
    cokernel.π (coefficientSourceLift (S.map F)) ≫
        (leftCokernelModelMap (S.mapNatTrans τ) ≫ (coefficientLeftCokernelIso S G).hom) =
        (coefficientKernelIso S F).hom ≫ τ.app (kernel S.g) ≫
          cokernel.π (G.map (coefficientSourceLift S)) := by
      rw [← Category.assoc, leftCokernelModelMap_π, Category.assoc,
        coefficientLeftCokernelIso_π, ← Category.assoc,
        coefficientKernelIso_naturality, Category.assoc]
    _ = cokernel.π (coefficientSourceLift (S.map F)) ≫
        ((coefficientLeftCokernelIso S F).hom ≫ leftDefectCoefficientMap S F G τ) := by
      symm
      rw [← Category.assoc, coefficientLeftCokernelIso_π, Category.assoc,
        leftDefectCoefficientMap_π]

/-- **The right homology-defect comparison is coefficient-natural.**
Assume zero-preserving \(F,G\) preserve the individual cokernel of \(S.f\).
The native homology map of \(S.\operatorname{mapNatTrans}(\tau)\) commutes
with \(H(S\circ F)\cong\ker(Fe)\) and the actual right-defect kernel map.

Source: derived here. -/
theorem mappedHomologyKernelDefectIso_hom_naturality (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    [PreservesColimit (parallelPair S.f 0) F] [PreservesColimit (parallelPair S.f 0) G] :
    homologyMap (S.mapNatTrans τ) ≫ (mappedHomologyKernelDefectIso S G).hom =
      (mappedHomologyKernelDefectIso S F).hom ≫ rightDefectCoefficientMap S F G τ := by
  change homologyMap (S.mapNatTrans τ) ≫
      ((RightHomologyData.ofHasCokernelOfHasKernel (S.map G)).homologyIso.hom ≫
        (coefficientRightKernelIso S G).hom) =
    ((RightHomologyData.ofHasCokernelOfHasKernel (S.map F)).homologyIso.hom ≫
      (coefficientRightKernelIso S F).hom) ≫ rightDefectCoefficientMap S F G τ
  rw [← Category.assoc, (rightNativeModelMapData (S.mapNatTrans τ)).homologyMap_comm,
    Category.assoc, coefficientRightKernelIso_naturality, ← Category.assoc]

/-- **The inverse right homology-defect comparison is coefficient-natural.**
Under the same individual cokernel-preservation hypotheses, the inverse
comparison to native homology commutes with the same \(\tau\) and kernel map.

Source: derived here. -/
theorem mappedHomologyKernelDefectIso_inv_naturality (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    [PreservesColimit (parallelPair S.f 0) F] [PreservesColimit (parallelPair S.f 0) G] :
    rightDefectCoefficientMap S F G τ ≫ (mappedHomologyKernelDefectIso S G).inv =
      (mappedHomologyKernelDefectIso S F).inv ≫ homologyMap (S.mapNatTrans τ) := by
  apply (cancel_epi (mappedHomologyKernelDefectIso S F).hom).mp
  rw [← Category.assoc, ← mappedHomologyKernelDefectIso_hom_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- **The left homology-defect comparison is coefficient-natural.**
If zero-preserving \(F,G\) preserve the individual kernel of \(S.g\),
the native homology map of the same \(S.\operatorname{mapNatTrans}(\tau)\)
commutes with \(H(S\circ F)\cong\operatorname{coker}(Fr)\) and its actual map.

Source: derived here. -/
theorem mappedHomologyCokernelDefectIso_hom_naturality (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    [PreservesLimit (parallelPair S.g 0) F] [PreservesLimit (parallelPair S.g 0) G] :
    homologyMap (S.mapNatTrans τ) ≫ (mappedHomologyCokernelDefectIso S G).hom =
      (mappedHomologyCokernelDefectIso S F).hom ≫ leftDefectCoefficientMap S F G τ := by
  change homologyMap (S.mapNatTrans τ) ≫
      ((LeftHomologyData.ofHasKernelOfHasCokernel (S.map G)).homologyIso.hom ≫
        (coefficientLeftCokernelIso S G).hom) =
    ((LeftHomologyData.ofHasKernelOfHasCokernel (S.map F)).homologyIso.hom ≫
      (coefficientLeftCokernelIso S F).hom) ≫ leftDefectCoefficientMap S F G τ
  rw [← Category.assoc, (leftNativeModelMapData (S.mapNatTrans τ)).homologyMap_comm,
    Category.assoc, coefficientLeftCokernelIso_naturality, ← Category.assoc]

/-- **The inverse left homology-defect comparison is coefficient-natural.**
With the same individual kernel-preservation hypotheses, the inverse
comparison commutes with the actual left-defect cokernel map and native
homology map of the original coefficient transformation.

Source: derived here. -/
theorem mappedHomologyCokernelDefectIso_inv_naturality (S : ShortComplex C) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    [PreservesLimit (parallelPair S.g 0) F] [PreservesLimit (parallelPair S.g 0) G] :
    leftDefectCoefficientMap S F G τ ≫ (mappedHomologyCokernelDefectIso S G).inv =
      (mappedHomologyCokernelDefectIso S F).inv ≫ homologyMap (S.mapNatTrans τ) := by
  apply (cancel_epi (mappedHomologyCokernelDefectIso S F).hom).mp
  rw [← Category.assoc, ← mappedHomologyCokernelDefectIso_hom_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

private theorem coefficientCokernelIso_source {S T : ShortComplex C} (φ : S ⟶ T)
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair S.f 0) F] [PreservesColimit (parallelPair T.f 0) F] :
    defectCokernelMap ((F.mapShortComplex).map φ) ≫ (coefficientCokernelIso T F).hom =
      (coefficientCokernelIso S F).hom ≫ F.map (defectCokernelMap φ) := by
  change cokernel.map (F.map S.f) (F.map T.f) (F.map φ.τ₁) (F.map φ.τ₂) _ ≫
      cokernelComparison T.f F =
    cokernelComparison S.f F ≫ F.map (cokernel.map S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm)
  exact cokernel_map_comp_cokernelComparison S.f F T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm

private theorem coefficientKernelIso_source {S T : ShortComplex C} (φ : S ⟶ T)
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair S.g 0) F] [PreservesLimit (parallelPair T.g 0) F] :
    defectKernelMap ((F.mapShortComplex).map φ) ≫ (coefficientKernelIso T F).hom =
      (coefficientKernelIso S F).hom ≫ F.map (defectKernelMap φ) := by
  have h : (coefficientKernelIso S F).inv ≫ defectKernelMap ((F.mapShortComplex).map φ) =
      F.map (defectKernelMap φ) ≫ (coefficientKernelIso T F).inv := by
    rw [coefficientKernelIso_inv, coefficientKernelIso_inv]
    change kernelComparison S.g F ≫
        kernel.map (F.map S.g) (F.map T.g) (F.map φ.τ₂) (F.map φ.τ₃) _ =
      F.map (kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm) ≫ kernelComparison T.g F
    exact kernelComparison_comp_kernel_map S.g F T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm
  apply (cancel_mono (coefficientKernelIso T F).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Category.assoc, ← h, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- **The original source map induces the right-defect map after coefficients.**
For \(\phi:S\to T\) and zero-preserving \(F\), the original descent square
maps to \(D\) and gives \(\ker(Fe_S)\to\ker(Fe_T)\).
This map uses \(F(c_\phi)\) and \(F(\phi_3)\).

Source: derived here. -/
def rightDefectSourceMap {S T : ShortComplex C} (φ : S ⟶ T)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    kernel (F.map (coefficientSourceDescent S)) ⟶
      kernel (F.map (coefficientSourceDescent T)) :=
  kernel.map _ _ (F.map (defectCokernelMap φ)) (F.map φ.τ₃)
    (by rw [← F.map_comp, ← defectCokernelMap_descent φ, F.map_comp])

/-- **The source right-defect map has its original mapped inclusion square.**
For \(\phi:S\to T\), it composes with \(\iota_{Fe_T}\) to
\(F(c_\phi)\circ\iota_{Fe_S}\).

Source: derived here. -/
@[reassoc]
theorem rightDefectSourceMap_ι {S T : ShortComplex C} (φ : S ⟶ T)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    rightDefectSourceMap φ F ≫ kernel.ι (F.map (coefficientSourceDescent T)) =
      kernel.ι (F.map (coefficientSourceDescent S)) ≫ F.map (defectCokernelMap φ) :=
  kernel.lift_ι _ _ _

/-- **The original source map induces the left-defect map after coefficients.**
For \(\phi:S\to T\) and zero-preserving \(F\), the original lift square gives
\(\operatorname{coker}(Fr_S)\to\operatorname{coker}(Fr_T)\).
The two maps of that square are \(F(\phi_1)\) and \(F(k_\phi)\).

Source: derived here. -/
def leftDefectSourceMap {S T : ShortComplex C} (φ : S ⟶ T)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    cokernel (F.map (coefficientSourceLift S)) ⟶
      cokernel (F.map (coefficientSourceLift T)) :=
  cokernel.map _ _ (F.map φ.τ₁) (F.map (defectKernelMap φ))
    (by rw [← F.map_comp, defectKernelMap_lift φ, F.map_comp])

/-- **The source left-defect map has its original mapped projection square.**
For \(\phi:S\to T\), it sends \(\pi_{Fr_S}\) to
\(\pi_{Fr_T}\circ F(k_\phi)\).

Source: derived here. -/
@[reassoc]
theorem leftDefectSourceMap_π {S T : ShortComplex C} (φ : S ⟶ T)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    cokernel.π (F.map (coefficientSourceLift S)) ≫ leftDefectSourceMap φ F =
      F.map (defectKernelMap φ) ≫ cokernel.π (F.map (coefficientSourceLift T)) :=
  cokernel.π_desc _ _ _

/-- **Source and coefficient maps commute on the actual right defects.**
For \(\phi:S\to T\) and \(\tau:F\to G\), the two routes from \(\ker(Fe_S)\)
to \(\ker(Ge_T)\) agree by the original naturality square of \(c_\phi\).
Only zero preservation is required.

Source: derived here. -/
theorem rightDefect_source_coefficient_interchange {S T : ShortComplex C}
    (φ : S ⟶ T) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    rightDefectSourceMap φ F ≫ rightDefectCoefficientMap T F G τ =
      rightDefectCoefficientMap S F G τ ≫ rightDefectSourceMap φ G := by
  apply (cancel_mono (kernel.ι (G.map (coefficientSourceDescent T)))).mp
  calc
    (rightDefectSourceMap φ F ≫ rightDefectCoefficientMap T F G τ) ≫ kernel.ι _ =
        kernel.ι (F.map (coefficientSourceDescent S)) ≫
          F.map (defectCokernelMap φ) ≫ τ.app (cokernel T.f) := by
      rw [Category.assoc, rightDefectCoefficientMap_ι, ← Category.assoc,
        rightDefectSourceMap_ι, Category.assoc]
    _ = kernel.ι (F.map (coefficientSourceDescent S)) ≫
        τ.app (cokernel S.f) ≫ G.map (defectCokernelMap φ) := by
      rw [τ.naturality]
    _ = (rightDefectCoefficientMap S F G τ ≫ rightDefectSourceMap φ G) ≫ kernel.ι _ := by
      symm
      rw [Category.assoc, rightDefectSourceMap_ι, ← Category.assoc,
        rightDefectCoefficientMap_ι, Category.assoc]

/-- **Source and coefficient maps commute on the actual left defects.**
For the same \(\phi,\tau\), the two routes from \(\operatorname{coker}(Fr_S)\)
to \(\operatorname{coker}(Gr_T)\) agree by naturality of the original kernel map.

Source: derived here. -/
theorem leftDefect_source_coefficient_interchange {S T : ShortComplex C}
    (φ : S ⟶ T) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    leftDefectSourceMap φ F ≫ leftDefectCoefficientMap T F G τ =
      leftDefectCoefficientMap S F G τ ≫ leftDefectSourceMap φ G := by
  apply (cancel_epi (cokernel.π (F.map (coefficientSourceLift S)))).mp
  calc
    cokernel.π _ ≫ (leftDefectSourceMap φ F ≫ leftDefectCoefficientMap T F G τ) =
        F.map (defectKernelMap φ) ≫ τ.app (kernel T.g) ≫
          cokernel.π (G.map (coefficientSourceLift T)) := by
      rw [← Category.assoc, leftDefectSourceMap_π, Category.assoc, leftDefectCoefficientMap_π]
    _ = τ.app (kernel S.g) ≫ G.map (defectKernelMap φ) ≫
        cokernel.π (G.map (coefficientSourceLift T)) := by
      rw [← Category.assoc, τ.naturality, Category.assoc]
    _ = cokernel.π _ ≫ (leftDefectCoefficientMap S F G τ ≫ leftDefectSourceMap φ G) := by
      symm
      rw [← Category.assoc, leftDefectCoefficientMap_π, Category.assoc, leftDefectSourceMap_π]

private theorem coefficientRightKernelIso_source {S T : ShortComplex C} (φ : S ⟶ T)
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair S.f 0) F] [PreservesColimit (parallelPair T.f 0) F] :
    rightKernelModelMap ((F.mapShortComplex).map φ) ≫ (coefficientRightKernelIso T F).hom =
      (coefficientRightKernelIso S F).hom ≫ rightDefectSourceMap φ F := by
  apply (cancel_mono (kernel.ι (F.map (coefficientSourceDescent T)))).mp
  calc
    (rightKernelModelMap ((F.mapShortComplex).map φ) ≫ (coefficientRightKernelIso T F).hom) ≫
        kernel.ι (F.map (coefficientSourceDescent T)) =
        (kernel.ι (coefficientSourceDescent (S.map F)) ≫ (coefficientCokernelIso S F).hom) ≫
          F.map (defectCokernelMap φ) := by
      rw [Category.assoc, coefficientRightKernelIso_ι, ← Category.assoc, rightKernelModelMap_ι,
        Category.assoc, coefficientCokernelIso_source, ← Category.assoc]
    _ = ((coefficientRightKernelIso S F).hom ≫ rightDefectSourceMap φ F) ≫
        kernel.ι (F.map (coefficientSourceDescent T)) := by
      symm
      rw [Category.assoc, rightDefectSourceMap_ι, ← Category.assoc, coefficientRightKernelIso_ι]

private theorem coefficientLeftCokernelIso_source {S T : ShortComplex C} (φ : S ⟶ T)
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair S.g 0) F] [PreservesLimit (parallelPair T.g 0) F] :
    leftCokernelModelMap ((F.mapShortComplex).map φ) ≫ (coefficientLeftCokernelIso T F).hom =
      (coefficientLeftCokernelIso S F).hom ≫ leftDefectSourceMap φ F := by
  apply (cancel_epi (cokernel.π (coefficientSourceLift (S.map F)))).mp
  calc
    cokernel.π (coefficientSourceLift (S.map F)) ≫
        (leftCokernelModelMap ((F.mapShortComplex).map φ) ≫ (coefficientLeftCokernelIso T F).hom) =
        (coefficientKernelIso S F).hom ≫ F.map (defectKernelMap φ) ≫
          cokernel.π (F.map (coefficientSourceLift T)) := by
      rw [← Category.assoc, leftCokernelModelMap_π, Category.assoc, coefficientLeftCokernelIso_π,
        ← Category.assoc, coefficientKernelIso_source, Category.assoc]
    _ = cokernel.π (coefficientSourceLift (S.map F)) ≫
        ((coefficientLeftCokernelIso S F).hom ≫ leftDefectSourceMap φ F) := by
      symm
      rw [← Category.assoc, coefficientLeftCokernelIso_π, Category.assoc, leftDefectSourceMap_π]

/-- **The right homology-defect comparison is natural in the original source.**
Let \(F\) preserve the individual cokernels of \(S.f,T.f\), and let
\(\phi:S\to T\). The native homology map of \(F.\operatorname{mapShortComplex}(\phi)\)
commutes with the two right-defect isomorphisms and their actual source map.

Source: derived here. -/
theorem mappedHomologyKernelDefectIso_source_hom_naturality {S T : ShortComplex C}
    (φ : S ⟶ T) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair S.f 0) F] [PreservesColimit (parallelPair T.f 0) F] :
    homologyMap ((F.mapShortComplex).map φ) ≫ (mappedHomologyKernelDefectIso T F).hom =
      (mappedHomologyKernelDefectIso S F).hom ≫ rightDefectSourceMap φ F := by
  change homologyMap ((F.mapShortComplex).map φ) ≫
      ((RightHomologyData.ofHasCokernelOfHasKernel (T.map F)).homologyIso.hom ≫
        (coefficientRightKernelIso T F).hom) =
    ((RightHomologyData.ofHasCokernelOfHasKernel (S.map F)).homologyIso.hom ≫
      (coefficientRightKernelIso S F).hom) ≫ rightDefectSourceMap φ F
  rw [← Category.assoc, (rightNativeModelMapData ((F.mapShortComplex).map φ)).homologyMap_comm,
    Category.assoc, coefficientRightKernelIso_source, ← Category.assoc]

/-- **The left homology-defect comparison is natural in the original source.**
If \(F\) preserves the individual kernels of \(S.g,T.g\), the actual native
homology map of the mapped original \(\phi:S\to T\) commutes with the two
left-defect isomorphisms and the original mapped lift square.

Source: derived here. -/
theorem mappedHomologyCokernelDefectIso_source_hom_naturality {S T : ShortComplex C}
    (φ : S ⟶ T) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair S.g 0) F] [PreservesLimit (parallelPair T.g 0) F] :
    homologyMap ((F.mapShortComplex).map φ) ≫ (mappedHomologyCokernelDefectIso T F).hom =
      (mappedHomologyCokernelDefectIso S F).hom ≫ leftDefectSourceMap φ F := by
  change homologyMap ((F.mapShortComplex).map φ) ≫
      ((LeftHomologyData.ofHasKernelOfHasCokernel (T.map F)).homologyIso.hom ≫
        (coefficientLeftCokernelIso T F).hom) =
    ((LeftHomologyData.ofHasKernelOfHasCokernel (S.map F)).homologyIso.hom ≫
      (coefficientLeftCokernelIso S F).hom) ≫ leftDefectSourceMap φ F
  rw [← Category.assoc, (leftNativeModelMapData ((F.mapShortComplex).map φ)).homologyMap_comm,
    Category.assoc, coefficientLeftCokernelIso_source, ← Category.assoc]

end CategoryTheory.ShortComplex
