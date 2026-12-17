/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyCoefficientComparison

/-!
# Identity and composition of the actual split homology comparison

For a complex \(K\) with splitting \(s\) in an abelian category, the
constructed comparison \(\chi_{F,s}:F(H_iK)\cong H_i(FK)\) is the identity
for the identity functor. For additive \(F:C\to D\) and \(G:D\to E\),
its composite coefficient comparison is the composition of the original two
comparisons followed by the actual native functor-composition isomorphism.

The same law is first proved on the existing native image model, where the
original image inclusion determines the maps. Ordinary homology then uses
the constructed image chart. No new model, exactness assumption, or proposed
composition isomorphism is supplied as an input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uE vE w

namespace HomologicalComplex.Splitting

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {I : Type w} {c : ComplexShape I} {K : HomologicalComplex C c}

private theorem map_comp_eq (s : Splitting K) (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] : (s.map F).map G = s.map (F ⋙ G) := by
  apply Splitting.ext
  intro i j
  rfl

private theorem native_composition_hom (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] :
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app K).hom = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro i
  rfl

/-- **The identity coefficient fixes the actual image model.** For abelian
\(C\), an arbitrary-shape complex \(K\), and splitting \(s\), the
constructed native image comparison for \(1_C\) is the identity on \(I_s\).

Source: derived here. -/
theorem homologyImageCoefficientIso_id (s : Splitting K) :
    homologyImageCoefficientIso s (𝟭 C) = Iso.refl (homologyImageModel s) := by
  apply Iso.ext
  apply (cancel_mono (image.ι (homologyProjector s))).mp
  rw [homologyImageCoefficientHom_ι, Category.id_comp]
  rfl

/-- **Additive coefficient composition preserves the original image comparison.**
Let \(C,D,E\) be abelian, \(K\) have shape \(c\) and splitting \(s\),
and let \(F:C\to D\), \(G:D\to E\) be additive. The actual image maps
satisfy \(u_{G\circ F,s}=u_{G,F(s)}G(u_{F,s})\), using the native mapped
complexes and the same original image inclusions.

Source: derived here. -/
theorem homologyImageCoefficientIso_comp_hom (s : Splitting K)
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] :
    (G.mapHomologicalComplex c).map (homologyImageCoefficientIso s F).hom ≫
        (homologyImageCoefficientIso (s.map F) G).hom =
      (homologyImageCoefficientIso s (F ⋙ G)).hom := by
  apply (cancel_mono (image.ι (homologyProjector (s.map (F ⋙ G))))).mp
  change ((G.mapHomologicalComplex c).map (homologyImageCoefficientHom s F) ≫
      homologyImageCoefficientHom (s.map F) G) ≫
        image.ι (homologyProjector ((s.map F).map G)) =
    homologyImageCoefficientHom s (F ⋙ G) ≫ image.ι (homologyProjector (s.map (F ⋙ G)))
  rw [Category.assoc, homologyImageCoefficientHom_ι, ← Functor.map_comp,
    homologyImageCoefficientHom_ι, homologyImageCoefficientHom_ι]
  rfl

/-- **The identity coefficient fixes the actual ordinary homology comparison.**
For abelian \(C\), a shape-\(c\) complex \(K\), actual splitting \(s\),
and degree \(i\), the constructed \(\chi_{1_C,s}\) is the identity of
the original native \(H_i(K)\).

Source: derived here. -/
theorem splitHomologyCoefficientIso_id (s : Splitting K) (i : I) :
    splitHomologyCoefficientIso s (𝟭 C) i = Iso.refl (K.homology i) := by
  apply Iso.ext
  apply (cancel_mono (homologyImageIso s i).hom).mp
  rw [splitHomologyCoefficientIso_image, homologyImageCoefficientIso_id]
  change (homologyImageIso s i).hom ≫ 𝟙 _ = 𝟙 _ ≫ (homologyImageIso s i).hom
  rw [Category.comp_id, Category.id_comp]

/-- **The two additive comparisons give the original composite comparison.**
Let \(C,D,E\) be abelian, \(K\) have shape \(c\), splitting \(s\), and
degree \(i\), and let \(F:C\to D\), \(G:D\to E\) be additive. Then
\(\chi_{G\circ F,s}=H_i(\delta_K)\chi_{G,F(s)}G(\chi_{F,s})\), where
\(\delta_K:G(F(K))\cong(G\circ F)(K)\) is the actual native
functor-composition comparison. The displayed factors are constructed maps.

Source: derived here. -/
theorem splitHomologyCoefficientIso_comp (s : Splitting K)
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] (i : I) :
    splitHomologyCoefficientIso s (F ⋙ G) i =
      G.mapIso (splitHomologyCoefficientIso s F i) ≪≫
        (splitHomologyCoefficientIso (s.map F) G i ≪≫
          (HomologicalComplex.homologyFunctor E c i).mapIso
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app K)) := by
  have hu : G.map ((homologyImageCoefficientIso s F).hom.f i) ≫
        (homologyImageCoefficientIso (s.map F) G).hom.f i =
      (homologyImageCoefficientIso s (F ⋙ G)).hom.f i := by
    have h := congrArg
      (fun f : ((F ⋙ G).mapHomologicalComplex c).obj (homologyImageModel s) ⟶
        homologyImageModel (s.map (F ⋙ G)) => f.f i)
      (homologyImageCoefficientIso_comp_hom s F G)
    simpa only [HomologicalComplex.comp_f] using h
  apply Iso.ext
  change (splitHomologyCoefficientIso s (F ⋙ G) i).hom =
    G.map (splitHomologyCoefficientIso s F i).hom ≫
      ((splitHomologyCoefficientIso (s.map F) G i).hom ≫
        (HomologicalComplex.homologyFunctor E c i).map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app K).hom)
  rw [native_composition_hom, Functor.map_id, Category.comp_id]
  apply (cancel_mono (homologyImageIso ((s.map F).map G) i).hom).mp
  calc
    _ = G.map (F.map (homologyImageIso s i).hom) ≫
        (homologyImageCoefficientIso s (F ⋙ G)).hom.f i := by
      rw [map_comp_eq, splitHomologyCoefficientIso_image]
      rfl
    _ = G.map (F.map (homologyImageIso s i).hom) ≫
        (G.map ((homologyImageCoefficientIso s F).hom.f i) ≫
          (homologyImageCoefficientIso (s.map F) G).hom.f i) := by rw [hu]
    _ = G.map ((splitHomologyCoefficientIso s F i).hom ≫
        (homologyImageIso (s.map F) i).hom) ≫
          (homologyImageCoefficientIso (s.map F) G).hom.f i := by
      rw [splitHomologyCoefficientIso_image, G.map_comp, Category.assoc]
    _ = (G.map (splitHomologyCoefficientIso s F i).hom ≫
        (splitHomologyCoefficientIso (s.map F) G i).hom) ≫
          (homologyImageIso ((s.map F).map G) i).hom := by
      rw [Category.assoc, splitHomologyCoefficientIso_image, ← Category.assoc,
        ← G.map_comp]

end HomologicalComplex.Splitting
