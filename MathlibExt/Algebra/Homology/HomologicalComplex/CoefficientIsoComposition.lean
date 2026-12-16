/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesCoefficientIso
public import MathlibExt.Algebra.Homology.HomologicalComplex.OpcyclesCoefficientIso

/-!
**Composition of inverse coefficient comparisons.**

Let \(H : C \to D\) and \(G : D \to E\) preserve zero morphisms in
categories with native homology. At a complex \(K\) and an index \(i\),
the inverse comparison for \(G \circ H\) factors through the inverse
comparisons for \(H\) and \(G\), with the native isomorphism between
successive and composite maps of complexes. Vertical and horizontal
composition of natural coefficient isomorphisms respects these inverse
squares. Every invertibility hypothesis is attached to a displayed
comparison at a particular complex.

Source: derived here.
-/

@[expose] public noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
  [CategoryWithHomology C]
variable {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]
  [CategoryWithHomology D]
variable {E : Type u₃} [Category.{v₃} E] [HasZeroMorphisms E]
  [CategoryWithHomology E]
variable {ι : Type*} (H : C ⥤ D) [H.PreservesZeroMorphisms]
  (c : ComplexShape ι) (i : ι)

/-- **The inverse cycles comparison for a composite functor.**
Assume the cycles comparisons for \(H\) at \(K\), for \(G\) at
\(HK\), and for \(G \circ H\) at \(K\) are invertible. The inverse
for the composite is the cycles map of the inverse native composition
isomorphism followed by the two successive inverse comparisons.
Source: derived here. -/
lemma cyclesComparison_inv_comp
    (G : D ⥤ E) [G.PreservesZeroMorphisms] (K : HomologicalComplex C c)
    [IsIso (H.cyclesComparison c i K)]
    [IsIso (G.cyclesComparison c i ((H.mapHomologicalComplex c).obj K))]
    [IsIso ((H ⋙ G).cyclesComparison c i K)] :
    inv ((H ⋙ G).cyclesComparison c i K) =
      cyclesMap ((Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ G)) c).inv.app K) i ≫
        inv (G.cyclesComparison c i ((H.mapHomologicalComplex c).obj K)) ≫
          G.map (inv (H.cyclesComparison c i K)) := by
  apply (cancel_epi ((H ⋙ G).cyclesComparison c i K)).1
  calc
    (H ⋙ G).cyclesComparison c i K ≫ inv ((H ⋙ G).cyclesComparison c i K) =
        𝟙 _ := by simp
    _ = G.map (H.cyclesComparison c i K) ≫
        G.map (inv (H.cyclesComparison c i K)) := by
      rw [← G.map_comp]
      simp
    _ = (G.map (H.cyclesComparison c i K) ≫
        G.cyclesComparison c i ((H.mapHomologicalComplex c).obj K)) ≫
        (inv (G.cyclesComparison c i ((H.mapHomologicalComplex c).obj K)) ≫
          G.map (inv (H.cyclesComparison c i K))) := by
      simp [Category.assoc]
    _ = ((H ⋙ G).cyclesComparison c i K ≫
        cyclesMap ((Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ G)) c).inv.app K) i) ≫
        (inv (G.cyclesComparison c i ((H.mapHomologicalComplex c).obj K)) ≫
          G.map (inv (H.cyclesComparison c i K))) := by
      rw [H.cyclesComparison_comp c i G K]
    _ = _ := by simp only [Category.assoc]

/-- **Successive inverse cycles comparisons in composite coordinates.**
Under the same invertibility hypotheses, the successive inverse
comparisons are the cycles map of the forward native composition
isomorphism followed by the inverse comparison for \(G \circ H\).
Source: derived here. -/
lemma cyclesComparison_inv_comp_hom
    (G : D ⥤ E) [G.PreservesZeroMorphisms] (K : HomologicalComplex C c)
    [IsIso (H.cyclesComparison c i K)]
    [IsIso (G.cyclesComparison c i ((H.mapHomologicalComplex c).obj K))]
    [IsIso ((H ⋙ G).cyclesComparison c i K)] :
    inv (G.cyclesComparison c i ((H.mapHomologicalComplex c).obj K)) ≫
        G.map (inv (H.cyclesComparison c i K)) =
      cyclesMap ((Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ G)) c).hom.app K) i ≫
        inv ((H ⋙ G).cyclesComparison c i K) := by
  rw [H.cyclesComparison_inv_comp c i G K]
  let eK := (cyclesFunctor E c i).mapIso
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ G)) c).app K)
  change inv (G.cyclesComparison c i ((H.mapHomologicalComplex c).obj K)) ≫
      G.map (inv (H.cyclesComparison c i K)) =
    eK.hom ≫ (eK.inv ≫
      inv (G.cyclesComparison c i ((H.mapHomologicalComplex c).obj K)) ≫
        G.map (inv (H.cyclesComparison c i K)))
  simp [Category.assoc]

/-- **The inverse opcycles comparison for a composite functor.**
Assume the opcycles comparisons for \(H\) at \(K\), for \(G\) at
\(HK\), and for \(G \circ H\) at \(K\) are invertible. Their
successive inverses followed by the opcycles map of the forward native
composition isomorphism give the inverse comparison for the composite.
Source: derived here. -/
lemma opcyclesComparison_inv_comp
    (G : D ⥤ E) [G.PreservesZeroMorphisms] (K : HomologicalComplex C c)
    [IsIso (H.opcyclesComparison c i K)]
    [IsIso (G.opcyclesComparison c i ((H.mapHomologicalComplex c).obj K))]
    [IsIso ((H ⋙ G).opcyclesComparison c i K)] :
    inv ((H ⋙ G).opcyclesComparison c i K) =
      G.map (inv (H.opcyclesComparison c i K)) ≫
        inv (G.opcyclesComparison c i ((H.mapHomologicalComplex c).obj K)) ≫
          opcyclesMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ G)) c).hom.app K) i := by
  apply (cancel_mono ((H ⋙ G).opcyclesComparison c i K)).1
  calc
    inv ((H ⋙ G).opcyclesComparison c i K) ≫ (H ⋙ G).opcyclesComparison c i K =
        𝟙 _ := by simp
    _ = G.map (inv (H.opcyclesComparison c i K)) ≫
        G.map (H.opcyclesComparison c i K) := by
      rw [← G.map_comp]
      simp
    _ = (G.map (inv (H.opcyclesComparison c i K)) ≫
        inv (G.opcyclesComparison c i ((H.mapHomologicalComplex c).obj K))) ≫
        (G.opcyclesComparison c i ((H.mapHomologicalComplex c).obj K) ≫
          G.map (H.opcyclesComparison c i K)) := by
      simp [Category.assoc]
    _ = (G.map (inv (H.opcyclesComparison c i K)) ≫
        inv (G.opcyclesComparison c i ((H.mapHomologicalComplex c).obj K))) ≫
        (opcyclesMap ((Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ G)) c).hom.app K) i ≫
          (H ⋙ G).opcyclesComparison c i K) := by
      rw [H.opcyclesComparison_comp c i G K]
    _ = _ := by simp only [Category.assoc]

/-- **Successive inverse opcycles comparisons in composite coordinates.**
The composite of the two successive inverse opcycles comparisons equals
 the inverse comparison for \(G \circ H\) followed by the opcycles map
of the inverse native composition isomorphism.
Source: derived here. -/
lemma opcyclesComparison_inv_comp_inv
    (G : D ⥤ E) [G.PreservesZeroMorphisms] (K : HomologicalComplex C c)
    [IsIso (H.opcyclesComparison c i K)]
    [IsIso (G.opcyclesComparison c i ((H.mapHomologicalComplex c).obj K))]
    [IsIso ((H ⋙ G).opcyclesComparison c i K)] :
    G.map (inv (H.opcyclesComparison c i K)) ≫
        inv (G.opcyclesComparison c i ((H.mapHomologicalComplex c).obj K)) =
      inv ((H ⋙ G).opcyclesComparison c i K) ≫
        opcyclesMap ((Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ G)) c).inv.app K) i := by
  rw [H.opcyclesComparison_inv_comp c i G K]
  let eK := (opcyclesFunctor E c i).mapIso
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ G)) c).app K)
  change G.map (inv (H.opcyclesComparison c i K)) ≫
      inv (G.opcyclesComparison c i ((H.mapHomologicalComplex c).obj K)) =
    (G.map (inv (H.opcyclesComparison c i K)) ≫
      inv (G.opcyclesComparison c i ((H.mapHomologicalComplex c).obj K)) ≫ eK.hom) ≫ eK.inv
  simp [Category.assoc]

/-- **Vertical composition of forward inverse cycles squares.**
For \(e : H \cong H'\) and \(f : H' \cong H''\), invertible
endpoint comparisons identify the inverse square for \(e f\) with the
successive coefficient components on \(Z_i K\).
Source: derived here. -/
@[reassoc]
lemma cyclesComparison_inv_natIso_trans_hom
    {H' H'' : C ⥤ D} [H'.PreservesZeroMorphisms] [H''.PreservesZeroMorphisms]
    (e : H ≅ H') (f : H' ≅ H'') (K : HomologicalComplex C c)
    [IsIso (H.cyclesComparison c i K)] [IsIso (H''.cyclesComparison c i K)] :
    cyclesMap (((e ≪≫ f).hom.mapHomologicalComplex c).app K) i ≫
        inv (H''.cyclesComparison c i K) =
      inv (H.cyclesComparison c i K) ≫
        e.hom.app (K.cycles i) ≫ f.hom.app (K.cycles i) := by
  simpa only [Iso.trans_hom, NatTrans.comp_app, Category.assoc] using
    H.cyclesComparison_inv_natIso_hom c i (e ≪≫ f) K

/-- **Vertical composition of inverse coefficient cycles squares.**
For the same coefficient isomorphisms, the inverse of their composite
acts on \(Z_i K\) by \(f^{-1}\) followed by \(e^{-1}\).
Source: derived here. -/
@[reassoc]
lemma cyclesComparison_inv_natIso_trans_inv
    {H' H'' : C ⥤ D} [H'.PreservesZeroMorphisms] [H''.PreservesZeroMorphisms]
    (e : H ≅ H') (f : H' ≅ H'') (K : HomologicalComplex C c)
    [IsIso (H.cyclesComparison c i K)] [IsIso (H''.cyclesComparison c i K)] :
    cyclesMap (((e ≪≫ f).inv.mapHomologicalComplex c).app K) i ≫
        inv (H.cyclesComparison c i K) =
      inv (H''.cyclesComparison c i K) ≫
        f.inv.app (K.cycles i) ≫ e.inv.app (K.cycles i) := by
  simpa only [Iso.trans_inv, NatTrans.comp_app, Category.assoc] using
    H.cyclesComparison_inv_natIso_inv c i (e ≪≫ f) K

/-- **Vertical composition of forward inverse opcycles squares.**
For \(e : H \cong H'\) and \(f : H' \cong H''\), invertible
endpoint opcycles comparisons identify the coefficient component of
\(e f\) with its two successive components.
Source: derived here. -/
@[reassoc]
lemma opcyclesComparison_inv_natIso_trans_hom
    {H' H'' : C ⥤ D} [H'.PreservesZeroMorphisms] [H''.PreservesZeroMorphisms]
    (e : H ≅ H') (f : H' ≅ H'') (K : HomologicalComplex C c)
    [IsIso (H.opcyclesComparison c i K)] [IsIso (H''.opcyclesComparison c i K)] :
    (e.hom.app (K.opcycles i) ≫ f.hom.app (K.opcycles i)) ≫
        inv (H''.opcyclesComparison c i K) =
      inv (H.opcyclesComparison c i K) ≫
        opcyclesMap (((e ≪≫ f).hom.mapHomologicalComplex c).app K) i := by
  simpa only [Iso.trans_hom, NatTrans.comp_app, Category.assoc] using
    H.opcyclesComparison_inv_natIso_hom c i (e ≪≫ f) K

/-- **Vertical composition of inverse coefficient opcycles squares.**
The inverse component of \(e f\) acts on \(\operatorname{Op}_i K\)
by \(f^{-1}\) followed by \(e^{-1}\), compatibly with the inverse
opcycles comparisons.
Source: derived here. -/
@[reassoc]
lemma opcyclesComparison_inv_natIso_trans_inv
    {H' H'' : C ⥤ D} [H'.PreservesZeroMorphisms] [H''.PreservesZeroMorphisms]
    (e : H ≅ H') (f : H' ≅ H'') (K : HomologicalComplex C c)
    [IsIso (H.opcyclesComparison c i K)] [IsIso (H''.opcyclesComparison c i K)] :
    (f.inv.app (K.opcycles i) ≫ e.inv.app (K.opcycles i)) ≫
        inv (H.opcyclesComparison c i K) =
      inv (H''.opcyclesComparison c i K) ≫
        opcyclesMap (((e ≪≫ f).inv.mapHomologicalComplex c).app K) i := by
  simpa only [Iso.trans_inv, NatTrans.comp_app, Category.assoc] using
    H.opcyclesComparison_inv_natIso_inv c i (e ≪≫ f) K

/-- **Horizontal coefficient isomorphisms on mapped complexes.**
Let \(e : H \cong H'\) and \(f : G \cong G'\). The map of a
complex induced by their horizontal composite is the native composition
isomorphism, the map induced by \(G e\), the map induced by \(f H'\),
and the inverse change of composition coordinates, in the displayed
order.
Source: derived here. -/
lemma coefficientIso_mapHomologicalComplex_comp_hom
    (G : D ⥤ E) [G.PreservesZeroMorphisms]
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms]
    {G' : D ⥤ E} [G'.PreservesZeroMorphisms]
    (e : H ≅ H') (f : G ≅ G') (K : HomologicalComplex C c) :
    (((isoWhiskerRight e G ≪≫ isoWhiskerLeft H' f).hom.mapHomologicalComplex c).app K) =
      (Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ G)) c).inv.app K ≫
        (G.mapHomologicalComplex c).map ((e.hom.mapHomologicalComplex c).app K) ≫
          (f.hom.mapHomologicalComplex c).app ((H'.mapHomologicalComplex c).obj K) ≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (H' ⋙ G')) c).hom.app K := by
  ext n
  change G.map (e.hom.app (K.X n)) ≫ f.hom.app (H'.obj (K.X n)) =
    𝟙 _ ≫ G.map (e.hom.app (K.X n)) ≫
      f.hom.app (H'.obj (K.X n)) ≫ 𝟙 _
  simp

/-- **The inverse horizontal coefficient map on complexes.**
With the same \(e\) and \(f\), the inverse horizontal coefficient
map changes composition coordinates, applies \(f^{-1} H'\), applies
\(G e^{-1}\), and restores the original coordinates.
Source: derived here. -/
lemma coefficientIso_mapHomologicalComplex_comp_inv
    (G : D ⥤ E) [G.PreservesZeroMorphisms]
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms]
    {G' : D ⥤ E} [G'.PreservesZeroMorphisms]
    (e : H ≅ H') (f : G ≅ G') (K : HomologicalComplex C c) :
    (((isoWhiskerRight e G ≪≫ isoWhiskerLeft H' f).inv.mapHomologicalComplex c).app K) =
      (Functor.mapHomologicalComplexCompIso (Iso.refl (H' ⋙ G')) c).inv.app K ≫
        (f.inv.mapHomologicalComplex c).app ((H'.mapHomologicalComplex c).obj K) ≫
          (G.mapHomologicalComplex c).map ((e.inv.mapHomologicalComplex c).app K) ≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ G)) c).hom.app K := by
  ext n
  change f.inv.app (H'.obj (K.X n)) ≫ G.map (e.inv.app (K.X n)) =
    𝟙 _ ≫ f.inv.app (H'.obj (K.X n)) ≫
      G.map (e.inv.app (K.X n)) ≫ 𝟙 _
  simp

/-- **Horizontal naturality of the inverse cycles comparison.**
For \(e : H \cong H'\) and \(f : G \cong G'\), assume the two
composite cycles comparisons at \(K\) are invertible. Their inverse
square has coefficient component \(G(e_{Z_i K})\) followed by
\(f_{H'(Z_i K)}\).
Source: derived here. -/
@[reassoc]
lemma cyclesComparison_inv_natIso_horizontal_hom
    (G : D ⥤ E) [G.PreservesZeroMorphisms]
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms]
    {G' : D ⥤ E} [G'.PreservesZeroMorphisms]
    (e : H ≅ H') (f : G ≅ G') (K : HomologicalComplex C c)
    [IsIso ((H ⋙ G).cyclesComparison c i K)]
    [IsIso ((H' ⋙ G').cyclesComparison c i K)] :
    cyclesMap (((isoWhiskerRight e G ≪≫ isoWhiskerLeft H' f).hom.mapHomologicalComplex c).app K) i ≫
        inv ((H' ⋙ G').cyclesComparison c i K) =
      inv ((H ⋙ G).cyclesComparison c i K) ≫
        G.map (e.hom.app (K.cycles i)) ≫ f.hom.app (H'.obj (K.cycles i)) := by
  simpa only [Iso.trans_hom, NatTrans.comp_app, Category.assoc] using
    (H ⋙ G).cyclesComparison_inv_natIso_hom c i
      (isoWhiskerRight e G ≪≫ isoWhiskerLeft H' f) K

/-- **Horizontal naturality for the inverse coefficient cycles map.**
Under the same hypotheses, the inverse horizontal component acts by
\(f^{-1}_{H'(Z_i K)}\) followed by \(G(e^{-1}_{Z_i K})\).
Source: derived here. -/
@[reassoc]
lemma cyclesComparison_inv_natIso_horizontal_inv
    (G : D ⥤ E) [G.PreservesZeroMorphisms]
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms]
    {G' : D ⥤ E} [G'.PreservesZeroMorphisms]
    (e : H ≅ H') (f : G ≅ G') (K : HomologicalComplex C c)
    [IsIso ((H ⋙ G).cyclesComparison c i K)]
    [IsIso ((H' ⋙ G').cyclesComparison c i K)] :
    cyclesMap (((isoWhiskerRight e G ≪≫ isoWhiskerLeft H' f).inv.mapHomologicalComplex c).app K) i ≫
        inv ((H ⋙ G).cyclesComparison c i K) =
      inv ((H' ⋙ G').cyclesComparison c i K) ≫
        f.inv.app (H'.obj (K.cycles i)) ≫ G.map (e.inv.app (K.cycles i)) := by
  simpa only [Iso.trans_inv, NatTrans.comp_app, Category.assoc] using
    (H ⋙ G).cyclesComparison_inv_natIso_inv c i
      (isoWhiskerRight e G ≪≫ isoWhiskerLeft H' f) K

/-- **Horizontal naturality of the inverse opcycles comparison.**
For the same coefficient isomorphisms and invertible composite opcycles
comparisons, the horizontal coefficient component on
\(\operatorname{Op}_i K\) commutes with their inverses.
Source: derived here. -/
@[reassoc]
lemma opcyclesComparison_inv_natIso_horizontal_hom
    (G : D ⥤ E) [G.PreservesZeroMorphisms]
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms]
    {G' : D ⥤ E} [G'.PreservesZeroMorphisms]
    (e : H ≅ H') (f : G ≅ G') (K : HomologicalComplex C c)
    [IsIso ((H ⋙ G).opcyclesComparison c i K)]
    [IsIso ((H' ⋙ G').opcyclesComparison c i K)] :
    (G.map (e.hom.app (K.opcycles i)) ≫ f.hom.app (H'.obj (K.opcycles i))) ≫
        inv ((H' ⋙ G').opcyclesComparison c i K) =
      inv ((H ⋙ G).opcyclesComparison c i K) ≫
        opcyclesMap
          (((isoWhiskerRight e G ≪≫ isoWhiskerLeft H' f).hom.mapHomologicalComplex c).app K) i := by
  simpa only [Iso.trans_hom, NatTrans.comp_app, Category.assoc] using
    (H ⋙ G).opcyclesComparison_inv_natIso_hom c i
      (isoWhiskerRight e G ≪≫ isoWhiskerLeft H' f) K

/-- **Horizontal naturality for the inverse coefficient opcycles map.**
The inverse horizontal component on \(\operatorname{Op}_i K\) is
\(f^{-1}_{H'(\operatorname{Op}_i K)}\) followed by
\(G(e^{-1}_{\operatorname{Op}_i K})\), compatibly with the inverse
opcycles comparisons.
Source: derived here. -/
@[reassoc]
lemma opcyclesComparison_inv_natIso_horizontal_inv
    (G : D ⥤ E) [G.PreservesZeroMorphisms]
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms]
    {G' : D ⥤ E} [G'.PreservesZeroMorphisms]
    (e : H ≅ H') (f : G ≅ G') (K : HomologicalComplex C c)
    [IsIso ((H ⋙ G).opcyclesComparison c i K)]
    [IsIso ((H' ⋙ G').opcyclesComparison c i K)] :
    (f.inv.app (H'.obj (K.opcycles i)) ≫ G.map (e.inv.app (K.opcycles i))) ≫
        inv ((H ⋙ G).opcyclesComparison c i K) =
      inv ((H' ⋙ G').opcyclesComparison c i K) ≫
        opcyclesMap
          (((isoWhiskerRight e G ≪≫ isoWhiskerLeft H' f).inv.mapHomologicalComplex c).app K) i := by
  simpa only [Iso.trans_inv, NatTrans.comp_app, Category.assoc] using
    (H ⋙ G).opcyclesComparison_inv_natIso_inv c i
      (isoWhiskerRight e G ≪≫ isoWhiskerLeft H' f) K

end CategoryTheory.Functor
