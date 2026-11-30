/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologyExtensionExactFunctor
public import MathlibExt.Algebra.Homology.HomologyFunctorComposition

/-!
# Composition of exact-functor homology extension comparisons

Let C,D,E be abelian categories and F:C→D, G:D→E preserve zero morphisms
and finite limits and colimits. For a short exact sequence S of c-complexes
and actual arrows k→i→j, the comparison for F⋙G agrees with first comparing
for F and then for G. This holds at the connecting cokernel, middle homology,
and connecting kernel. The final equation also records the native comparison
from successively mapped complexes to complexes mapped by F⋙G.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ u₃ v₁ v₂ v₃ w

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [Abelian C] [Abelian D] [Abelian E]
  {ι : Type w} {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex C c)}

private theorem mapped_projection_epi (T : C ⥤ E)
    [T.PreservesZeroMorphisms] [PreservesFiniteColimits T]
    {X Y : C} (f : X ⟶ Y) : Epi (T.map (cokernel.π f)) := by
  let q : CokernelCofork f :=
    CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)
  have hq : IsColimit q := cokernelIsCokernel f
  change Epi (q.map T).π
  exact epi_of_isColimit_cofork (c := q.map T) (CokernelCofork.mapIsColimit q hq T)

private theorem inverse_homology_comparison_comp (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : HomologicalComplex C c) (i : ι) :
    G.map ((HomologicalComplex.mapHomologyFunctorIso i F).app K).inv ≫
        ((HomologicalComplex.mapHomologyFunctorIso i G).app
          ((F.mapHomologicalComplex c).obj K)).inv =
      ((HomologicalComplex.mapHomologyFunctorIso i (F ⋙ G)).app K).inv := by
  change G.map ((K.sc i).mapHomologyIso F).inv ≫
      (((K.sc i).map F).mapHomologyIso G).inv =
    ((K.sc i).mapHomologyIso (F ⋙ G)).inv
  simp only [ShortComplex.mapHomologyIso_comp, Iso.trans_inv, Functor.mapIso_inv]

/-- For independently sized abelian C,D,E, zero-preserving exact F:C→D, G:D→E,
a short exact sequence S of c-complexes and i→j an actual shape arrow, the
connecting-cokernel comparison for F⋙G equals G applied to the F-comparison
followed by the G-comparison for S mapped by F. -/
theorem connectingCokernelMapFunctorIso_comp (hS : S.ShortExact)
    (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (i j : ι) (hij : c.Rel i j) :
    G.map (connectingCokernelMapFunctorIso hS F i j hij).hom ≫
        (connectingCokernelMapFunctorIso
          (hS.map_of_exact (F.mapHomologicalComplex c)) G i j hij).hom =
      (connectingCokernelMapFunctorIso hS (F ⋙ G) i j hij).hom := by
  let SF := S.map (F.mapHomologicalComplex c)
  let hF : SF.ShortExact := hS.map_of_exact (F.mapHomologicalComplex c)
  let SG := SF.map (G.mapHomologicalComplex c)
  let hG : SG.ShortExact := hF.map_of_exact (G.mapHomologicalComplex c)
  let eF := connectingCokernelMapFunctorIso hS F i j hij
  let eG := connectingCokernelMapFunctorIso hF G i j hij
  let eFG := connectingCokernelMapFunctorIso hS (F ⋙ G) i j hij
  let eHF := (HomologicalComplex.mapHomologyFunctorIso j F).app S.X₁
  let eHG := (HomologicalComplex.mapHomologyFunctorIso j G).app SF.X₁
  let eHFG := (HomologicalComplex.mapHomologyFunctorIso j (F ⋙ G)).app S.X₁
  let q := G.map (F.map (cokernel.π (hS.δ i j hij)))
  have hq : Epi q := mapped_projection_epi (F ⋙ G) (hS.δ i j hij)
  have hπF : F.map (cokernel.π (hS.δ i j hij)) ≫ eF.hom =
      eHF.inv ≫ cokernel.π (hF.δ i j hij) :=
    connectingCokernelMapFunctorIso_π_hom hS F i j hij
  have hπG : G.map (cokernel.π (hF.δ i j hij)) ≫ eG.hom =
      eHG.inv ≫ cokernel.π (hG.δ i j hij) :=
    connectingCokernelMapFunctorIso_π_hom hF G i j hij
  have hπFG : q ≫ eFG.hom = eHFG.inv ≫ cokernel.π (hG.δ i j hij) :=
    connectingCokernelMapFunctorIso_π_hom hS (F ⋙ G) i j hij
  have hH : G.map eHF.inv ≫ eHG.inv = eHFG.inv :=
    inverse_homology_comparison_comp F G S.X₁ j
  change G.map eF.hom ≫ eG.hom = eFG.hom
  apply (@cancel_epi E _ _ _ _ q hq _ _).1
  change G.map (F.map (cokernel.π (hS.δ i j hij))) ≫
    (G.map eF.hom ≫ eG.hom) = q ≫ eFG.hom
  rw [← Category.assoc, ← G.map_comp, hπF, G.map_comp, Category.assoc,
    hπG, ← Category.assoc, hH, ← hπFG]

/-- For abelian C,D,E, zero-preserving exact F:C→D, G:D→E, a short exact
sequence S of c-complexes and actual i→j, the connecting-kernel comparison
for F⋙G equals the two successive canonical comparisons. The comparison
is specified by the actual inclusion into degree-i homology of S₃. -/
theorem connectingKernelMapFunctorIso_comp (hS : S.ShortExact)
    (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (i j : ι) (hij : c.Rel i j) :
    G.map (connectingKernelMapFunctorIso hS F i j hij).hom ≫
        (connectingKernelMapFunctorIso
          (hS.map_of_exact (F.mapHomologicalComplex c)) G i j hij).hom =
      (connectingKernelMapFunctorIso hS (F ⋙ G) i j hij).hom := by
  let SF := S.map (F.mapHomologicalComplex c)
  let hF : SF.ShortExact := hS.map_of_exact (F.mapHomologicalComplex c)
  let SG := SF.map (G.mapHomologicalComplex c)
  let hG : SG.ShortExact := hF.map_of_exact (G.mapHomologicalComplex c)
  let eF := connectingKernelMapFunctorIso hS F i j hij
  let eG := connectingKernelMapFunctorIso hF G i j hij
  let eFG := connectingKernelMapFunctorIso hS (F ⋙ G) i j hij
  let eHF := (HomologicalComplex.mapHomologyFunctorIso i F).app S.X₃
  let eHG := (HomologicalComplex.mapHomologyFunctorIso i G).app SF.X₃
  let eHFG := (HomologicalComplex.mapHomologyFunctorIso i (F ⋙ G)).app S.X₃
  let r := kernel.ι (hG.δ i j hij)
  have hr : Mono r :=
    mono_of_isLimit_fork
      (c := KernelFork.ofι r (kernel.condition (hG.δ i j hij)))
      (kernelIsKernel (hG.δ i j hij))
  have hιF : eF.hom ≫ kernel.ι (hF.δ i j hij) =
      F.map (kernel.ι (hS.δ i j hij)) ≫ eHF.inv :=
    connectingKernelMapFunctorIso_hom_ι hS F i j hij
  have hιG : eG.hom ≫ r = G.map (kernel.ι (hF.δ i j hij)) ≫ eHG.inv :=
    connectingKernelMapFunctorIso_hom_ι hF G i j hij
  have hιFG : eFG.hom ≫ r =
      G.map (F.map (kernel.ι (hS.δ i j hij))) ≫ eHFG.inv :=
    connectingKernelMapFunctorIso_hom_ι hS (F ⋙ G) i j hij
  have hH : G.map eHF.inv ≫ eHG.inv = eHFG.inv :=
    inverse_homology_comparison_comp F G S.X₃ i
  change G.map eF.hom ≫ eG.hom = eFG.hom
  apply (@cancel_mono E _ _ _ _ r hr _ _).1
  rw [Category.assoc, hιG, ← Category.assoc, ← G.map_comp, hιF, G.map_comp,
    Category.assoc, hH, ← hιFG]

/-- For abelian C,D,E, exact zero-preserving F:C→D and G:D→E, a short exact
sequence S of c-complexes and actual k→i→j, the homology-extension comparison
for F⋙G equals G applied to the comparison for F followed by the comparison
for G. The equation holds for all three actual canonical component maps. -/
theorem homologyExtensionMapFunctorIso_comp (hS : S.ShortExact)
    (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    G.mapShortComplex.map (homologyExtensionMapFunctorIso hS F k i j hki hij).hom ≫
        (homologyExtensionMapFunctorIso
          (hS.map_of_exact (F.mapHomologicalComplex c)) G k i j hki hij).hom =
      (homologyExtensionMapFunctorIso hS (F ⋙ G) k i j hki hij).hom := by
  apply ShortComplex.hom_ext
  · simp only [ShortComplex.comp_τ₁, Functor.mapShortComplex_map_τ₁,
      homologyExtensionMapFunctorIso_hom_τ₁]
    exact connectingCokernelMapFunctorIso_comp hS F G k i hki
  · simp only [ShortComplex.comp_τ₂, Functor.mapShortComplex_map_τ₂,
      homologyExtensionMapFunctorIso_hom_τ₂]
    exact inverse_homology_comparison_comp F G S.X₂ i
  · simp only [ShortComplex.comp_τ₃, Functor.mapShortComplex_map_τ₃,
      homologyExtensionMapFunctorIso_hom_τ₃]
    exact connectingKernelMapFunctorIso_comp hS F G i j hij

private theorem complex_comp_iso_hom_id (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (K : HomologicalComplex C c) :
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app K).hom = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

private theorem sequence_comp_iso_hom_id (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    (S.mapNatIso (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c)).hom =
      𝟙 (S.map ((F ⋙ G).mapHomologicalComplex c)) := by
  apply ShortComplex.hom_ext
  · exact complex_comp_iso_hom_id F G S.X₁
  · exact complex_comp_iso_hom_id F G S.X₂
  · exact complex_comp_iso_hom_id F G S.X₃

/-- For independently sized abelian C,D,E and index type, exact zero-preserving
F:C→D, G:D→E and a short exact sequence S of c-complexes, the two-step homology
extension comparison agrees with the F⋙G comparison after the native
iterated-to-composite complex isomorphism. No comparison isomorphism is supplied. -/
theorem homologyExtensionMapFunctorIso_comp_comparison (hS : S.ShortExact)
    (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (G.mapShortComplex.map (homologyExtensionMapFunctorIso hS F k i j hki hij).hom ≫
      (homologyExtensionMapFunctorIso
        (hS.map_of_exact (F.mapHomologicalComplex c)) G k i j hki hij).hom) ≫
      homologyExtensionSequenceMap
        (S.mapNatIso (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c)).hom
        ((hS.map_of_exact (F.mapHomologicalComplex c)).map_of_exact
          (G.mapHomologicalComplex c))
        (hS.map_of_exact ((F ⋙ G).mapHomologicalComplex c)) k i j hki hij =
      (homologyExtensionMapFunctorIso hS (F ⋙ G) k i j hki hij).hom := by
  let T : ShortComplex (HomologicalComplex E c) :=
    S.map ((F ⋙ G).mapHomologicalComplex c)
  let hT : T.ShortExact := hS.map_of_exact ((F ⋙ G).mapHomologicalComplex c)
  have hid :
      homologyExtensionSequenceMap (𝟙 T)
        ((hS.map_of_exact (F.mapHomologicalComplex c)).map_of_exact
          (G.mapHomologicalComplex c)) hT k i j hki hij =
        𝟙 (hT.homologyExtensionSequence k i j hki hij) := by
    change homologyExtensionSequenceMap (𝟙 T) hT hT k i j hki hij = 𝟙 _
    exact homologyExtensionSequenceMap_id hT k i j hki hij
  rw [sequence_comp_iso_hom_id F G, hid, Category.comp_id]
  exact homologyExtensionMapFunctorIso_comp hS F G k i j hki hij

end CategoryTheory.ShortComplex.ShortExact
