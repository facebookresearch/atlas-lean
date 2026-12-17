/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SingleAdjunctionCoefficientIso
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesAdjunctionStructure
public import MathlibExt.Algebra.Homology.HomologicalComplex.OpcyclesAdjunctionStructure

/-!
**Units and counits under inverse coefficient transport.**

Let \(H : C \to D\) preserve zero morphisms between categories with
zero objects and native homology. For a complex shape \(c\) with
decidable equality on its indices, the native adjunctions are
\(\operatorname{single}_i \dashv Z_i\) and
\(\operatorname{Op}_i \dashv \operatorname{single}_i\).
Their units and counits commute with the native single-complex
isomorphism and the cycles or opcycles comparison for \(H\).
Invertible comparisons give explicit inverse transport, compatible with
both components of a natural coefficient isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

universe v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
  [HasZeroObject C] [CategoryWithHomology C]
variable {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]
  [HasZeroObject D] [CategoryWithHomology D]
variable {ι : Type*} [DecidableEq ι]
  (H : C ⥤ D) [H.PreservesZeroMorphisms] (c : ComplexShape ι) (i : ι)

/-- **Coefficient compatibility of the single-cycles unit.**
For \(A \in C\), \(H\) of the native unit followed by the cycles
comparison at \(\operatorname{single}_i A\) equals the native unit in
\(D\) followed by the cycles map of the inverse single-complex
isomorphism.
Source: derived here. -/
@[reassoc]
lemma singleCyclesAdjunction_unit_map_comparison (A : C) :
    H.map ((singleCyclesAdjunction C c i).unit.app A) ≫
        H.cyclesComparison c i ((single C c i).obj A) =
      (singleCyclesAdjunction D c i).unit.app (H.obj A) ≫
        cyclesMap ((singleMapHomologicalComplex H c i).inv.app A) i := by
  have h := fromSingleCyclesEquiv_map H c i A ((single C c i).obj A) (𝟙 _)
  rw [← singleCyclesAdjunction_homEquiv C c i A ((single C c i).obj A),
    Adjunction.homEquiv_id] at h
  rw [← singleCyclesAdjunction_homEquiv D c i (H.obj A)
      ((H.mapHomologicalComplex c).obj ((single C c i).obj A)),
    Adjunction.homEquiv_unit] at h
  simpa only [Functor.map_id, Category.comp_id] using h

/-- **Inverse transport of the single-cycles unit.**
If the cycles comparison at \(\operatorname{single}_i A\) is
invertible, the unit in \(D\), the cycles map of the inverse
single-complex isomorphism, and the inverse comparison recover
\(H\) of the unit in \(C\).
Source: derived here. -/
@[reassoc]
lemma singleCyclesAdjunction_unit_map_inv (A : C)
    [IsIso (H.cyclesComparison c i ((single C c i).obj A))] :
    (singleCyclesAdjunction D c i).unit.app (H.obj A) ≫
        cyclesMap ((singleMapHomologicalComplex H c i).inv.app A) i ≫
          inv (H.cyclesComparison c i ((single C c i).obj A)) =
      H.map ((singleCyclesAdjunction C c i).unit.app A) := by
  rw [← Category.assoc, ← singleCyclesAdjunction_unit_map_comparison H c i A]
  simp [Category.assoc]

/-- **Coefficient compatibility of the single-cycles counit.**
For \(K\), the single-complex map of the cycles comparison followed by
 the counit at \(HK\) equals the inverse single-complex isomorphism
followed by the image under \(H\) of the counit at \(K\).
Source: derived here. -/
@[reassoc]
lemma singleCyclesAdjunction_counit_map_comparison (K : HomologicalComplex C c) :
    (single D c i).map (H.cyclesComparison c i K) ≫
        (singleCyclesAdjunction D c i).counit.app ((H.mapHomologicalComplex c).obj K) =
      (singleMapHomologicalComplex H c i).inv.app (K.cycles i) ≫
        (H.mapHomologicalComplex c).map ((singleCyclesAdjunction C c i).counit.app K) := by
  have hc : fromSingleCyclesEquiv C c i (K.cycles i) K
      ((singleCyclesAdjunction C c i).counit.app K) = 𝟙 _ := by
    rw [← singleCyclesAdjunction_homEquiv C c i (K.cycles i) K,
      ← (singleCyclesAdjunction C c i).homEquiv_symm_id K]
    simp only [Equiv.apply_symm_apply]
  have h := fromSingleCyclesEquiv_map H c i (K.cycles i) K
    ((singleCyclesAdjunction C c i).counit.app K)
  rw [hc, H.map_id, Category.id_comp] at h
  have h' := congrArg
    (fromSingleCyclesEquiv D c i (H.obj (K.cycles i)) ((H.mapHomologicalComplex c).obj K)).symm h
  simp only [Equiv.symm_apply_apply] at h'
  rw [← singleCyclesAdjunction_homEquiv D c i (H.obj (K.cycles i))
      ((H.mapHomologicalComplex c).obj K), Adjunction.homEquiv_counit] at h'
  exact h'

/-- **Inverse transport of the single-cycles counit.**
If the cycles comparison at \(K\) is invertible, the counit at \(HK\)
is the single-complex map of its inverse followed by the native inverse
single-complex isomorphism and the mapped counit at \(K\).
Source: derived here. -/
@[reassoc]
lemma singleCyclesAdjunction_counit_map_inv (K : HomologicalComplex C c)
    [IsIso (H.cyclesComparison c i K)] :
    (singleCyclesAdjunction D c i).counit.app ((H.mapHomologicalComplex c).obj K) =
      (single D c i).map (inv (H.cyclesComparison c i K)) ≫
        (singleMapHomologicalComplex H c i).inv.app (K.cycles i) ≫
          (H.mapHomologicalComplex c).map ((singleCyclesAdjunction C c i).counit.app K) := by
  rw [← singleCyclesAdjunction_counit_map_comparison H c i K]
  rw [← Category.assoc, ← (single D c i).map_comp]
  simp

/-- **Coefficient compatibility of the opcycles-single unit.**
For \(K\), the unit at \(HK\) followed by the single-complex map of
 the opcycles comparison equals the mapped unit at \(K\) followed by
 the native single-complex isomorphism.
Source: derived here. -/
@[reassoc]
lemma opcyclesSingleAdjunction_unit_map_comparison (K : HomologicalComplex C c) :
    (opcyclesSingleAdjunction D c i).unit.app ((H.mapHomologicalComplex c).obj K) ≫
        (single D c i).map (H.opcyclesComparison c i K) =
      (H.mapHomologicalComplex c).map ((opcyclesSingleAdjunction C c i).unit.app K) ≫
        (singleMapHomologicalComplex H c i).hom.app (K.opcycles i) := by
  have hu : (toSingleOpcyclesEquiv C c i K (K.opcycles i)).symm
      ((opcyclesSingleAdjunction C c i).unit.app K) = 𝟙 _ := by
    rw [← opcyclesSingleAdjunction_homEquiv C c i K (K.opcycles i),
      ← (opcyclesSingleAdjunction C c i).homEquiv_id K]
    simp only [Equiv.symm_apply_apply]
  have h := toSingleOpcyclesEquiv_symm_map H c i (K.opcycles i) K
    ((opcyclesSingleAdjunction C c i).unit.app K)
  rw [hu, H.map_id, Category.comp_id] at h
  have h' := congrArg
    (toSingleOpcyclesEquiv D c i ((H.mapHomologicalComplex c).obj K) (H.obj (K.opcycles i))) h
  simp only [Equiv.apply_symm_apply] at h'
  rw [← opcyclesSingleAdjunction_homEquiv D c i ((H.mapHomologicalComplex c).obj K)
      (H.obj (K.opcycles i)), Adjunction.homEquiv_unit] at h'
  exact h'.symm

/-- **Inverse transport of the opcycles-single unit.**
If the opcycles comparison at \(K\) is invertible, the mapped native
unit, the single-complex isomorphism, and the single-complex map of its
inverse recover the unit at \(HK\).
Source: derived here. -/
@[reassoc]
lemma opcyclesSingleAdjunction_unit_map_inv (K : HomologicalComplex C c)
    [IsIso (H.opcyclesComparison c i K)] :
    (opcyclesSingleAdjunction D c i).unit.app ((H.mapHomologicalComplex c).obj K) =
      (H.mapHomologicalComplex c).map ((opcyclesSingleAdjunction C c i).unit.app K) ≫
        (singleMapHomologicalComplex H c i).hom.app (K.opcycles i) ≫
          (single D c i).map (inv (H.opcyclesComparison c i K)) := by
  rw [← Category.assoc, ← opcyclesSingleAdjunction_unit_map_comparison H c i K]
  rw [Category.assoc, ← (single D c i).map_comp]
  simp

/-- **Coefficient compatibility of the opcycles-single counit.**
For \(A\), the opcycles map of the forward single-complex isomorphism
followed by the counit in \(D\) equals the comparison at
\(\operatorname{single}_i A\) followed by \(H\) of the counit in \(C\).
Source: derived here. -/
@[reassoc]
lemma opcyclesSingleAdjunction_counit_map_comparison (A : C) :
    opcyclesMap ((singleMapHomologicalComplex H c i).hom.app A) i ≫
        (opcyclesSingleAdjunction D c i).counit.app (H.obj A) =
      H.opcyclesComparison c i ((single C c i).obj A) ≫
        H.map ((opcyclesSingleAdjunction C c i).counit.app A) := by
  have h := toSingleOpcyclesEquiv_symm_map H c i A ((single C c i).obj A) (𝟙 _)
  rw [← opcyclesSingleAdjunction_homEquiv C c i ((single C c i).obj A) A,
    Adjunction.homEquiv_symm_id] at h
  rw [← opcyclesSingleAdjunction_homEquiv D c i
      ((H.mapHomologicalComplex c).obj ((single C c i).obj A)) (H.obj A),
    Adjunction.homEquiv_counit] at h
  simpa only [Functor.map_id, Category.id_comp] using h

/-- **Inverse transport of the opcycles-single counit.**
If the opcycles comparison at \(\operatorname{single}_i A\) is
invertible, its inverse, the opcycles map of the single-complex
isomorphism, and the counit in \(D\) recover \(H\) of the counit in \(C\).
Source: derived here. -/
@[reassoc]
lemma opcyclesSingleAdjunction_counit_map_inv (A : C)
    [IsIso (H.opcyclesComparison c i ((single C c i).obj A))] :
    inv (H.opcyclesComparison c i ((single C c i).obj A)) ≫
        opcyclesMap ((singleMapHomologicalComplex H c i).hom.app A) i ≫
          (opcyclesSingleAdjunction D c i).counit.app (H.obj A) =
      H.map ((opcyclesSingleAdjunction C c i).counit.app A) := by
  rw [opcyclesSingleAdjunction_counit_map_comparison H c i A]
  simp [Category.assoc]

/-- **The forward coefficient square for inverse unit transport.**
For \(e : H \cong H'\), assume the two cycles comparisons at
\(\operatorname{single}_i A\) are invertible. The components \(e_A\)
and \(e_{Z_i(\operatorname{single}_i A)}\) commute with the two
inverse transports of the single-cycles unit.
Source: derived here. -/
@[reassoc]
lemma singleCyclesAdjunction_unit_map_inv_natIso_hom
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H') (A : C)
    [IsIso (H.cyclesComparison c i ((single C c i).obj A))]
    [IsIso (H'.cyclesComparison c i ((single C c i).obj A))] :
    e.hom.app A ≫
        ((singleCyclesAdjunction D c i).unit.app (H'.obj A) ≫
          cyclesMap ((singleMapHomologicalComplex H' c i).inv.app A) i ≫
            inv (H'.cyclesComparison c i ((single C c i).obj A))) =
      ((singleCyclesAdjunction D c i).unit.app (H.obj A) ≫
          cyclesMap ((singleMapHomologicalComplex H c i).inv.app A) i ≫
            inv (H.cyclesComparison c i ((single C c i).obj A))) ≫
        e.hom.app (((single C c i).obj A).cycles i) := by
  rw [singleCyclesAdjunction_unit_map_inv H' c i A,
    singleCyclesAdjunction_unit_map_inv H c i A]
  exact (e.hom.naturality ((singleCyclesAdjunction C c i).unit.app A)).symm

/-- **The inverse coefficient square for inverse unit transport.**
The inverse components of \(e : H \cong H'\) give the reverse square
between the inverse transports of the single-cycles unit at \(A\).
Source: derived here. -/
@[reassoc]
lemma singleCyclesAdjunction_unit_map_inv_natIso_inv
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H') (A : C)
    [IsIso (H.cyclesComparison c i ((single C c i).obj A))]
    [IsIso (H'.cyclesComparison c i ((single C c i).obj A))] :
    e.inv.app A ≫
        ((singleCyclesAdjunction D c i).unit.app (H.obj A) ≫
          cyclesMap ((singleMapHomologicalComplex H c i).inv.app A) i ≫
            inv (H.cyclesComparison c i ((single C c i).obj A))) =
      ((singleCyclesAdjunction D c i).unit.app (H'.obj A) ≫
          cyclesMap ((singleMapHomologicalComplex H' c i).inv.app A) i ≫
            inv (H'.cyclesComparison c i ((single C c i).obj A))) ≫
        e.inv.app (((single C c i).obj A).cycles i) := by
  simpa using singleCyclesAdjunction_unit_map_inv_natIso_hom H' c i e.symm A

/-- **The forward coefficient square for inverse counit transport.**
For \(e : H \cong H'\) and invertible cycles comparisons at \(K\),
 the single-complex map of the cycles map of \(e_K\) commutes with the
 two inverse transports of the single-cycles counit.
Source: derived here. -/
@[reassoc]
lemma singleCyclesAdjunction_counit_map_inv_natIso_hom
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [IsIso (H.cyclesComparison c i K)] [IsIso (H'.cyclesComparison c i K)] :
    (single D c i).map (cyclesMap ((e.hom.mapHomologicalComplex c).app K) i) ≫
        ((single D c i).map (inv (H'.cyclesComparison c i K)) ≫
          (singleMapHomologicalComplex H' c i).inv.app (K.cycles i) ≫
            (H'.mapHomologicalComplex c).map ((singleCyclesAdjunction C c i).counit.app K)) =
      ((single D c i).map (inv (H.cyclesComparison c i K)) ≫
          (singleMapHomologicalComplex H c i).inv.app (K.cycles i) ≫
            (H.mapHomologicalComplex c).map ((singleCyclesAdjunction C c i).counit.app K)) ≫
        (e.hom.mapHomologicalComplex c).app K := by
  rw [← singleCyclesAdjunction_counit_map_inv H' c i K,
    ← singleCyclesAdjunction_counit_map_inv H c i K]
  simpa using (singleCyclesAdjunction D c i).counit.naturality
    ((e.hom.mapHomologicalComplex c).app K)

/-- **The inverse coefficient square for inverse counit transport.**
The inverse induced complex isomorphism gives the reverse square for
 the two inverse transports of the single-cycles counit at \(K\).
Source: derived here. -/
@[reassoc]
lemma singleCyclesAdjunction_counit_map_inv_natIso_inv
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [IsIso (H.cyclesComparison c i K)] [IsIso (H'.cyclesComparison c i K)] :
    (single D c i).map (cyclesMap ((e.inv.mapHomologicalComplex c).app K) i) ≫
        ((single D c i).map (inv (H.cyclesComparison c i K)) ≫
          (singleMapHomologicalComplex H c i).inv.app (K.cycles i) ≫
            (H.mapHomologicalComplex c).map ((singleCyclesAdjunction C c i).counit.app K)) =
      ((single D c i).map (inv (H'.cyclesComparison c i K)) ≫
          (singleMapHomologicalComplex H' c i).inv.app (K.cycles i) ≫
            (H'.mapHomologicalComplex c).map ((singleCyclesAdjunction C c i).counit.app K)) ≫
        (e.inv.mapHomologicalComplex c).app K := by
  simpa using singleCyclesAdjunction_counit_map_inv_natIso_hom H' c i e.symm K

/-- **The forward coefficient square for inverse opcycles-unit transport.**
For \(e : H \cong H'\), invertible opcycles comparisons at \(K\)
make the induced complex map commute with the two inverse transports
of the opcycles-single unit and the single-complex map of its opcycles map.
Source: derived here. -/
@[reassoc]
lemma opcyclesSingleAdjunction_unit_map_inv_natIso_hom
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [IsIso (H.opcyclesComparison c i K)] [IsIso (H'.opcyclesComparison c i K)] :
    (e.hom.mapHomologicalComplex c).app K ≫
        ((H'.mapHomologicalComplex c).map ((opcyclesSingleAdjunction C c i).unit.app K) ≫
          (singleMapHomologicalComplex H' c i).hom.app (K.opcycles i) ≫
            (single D c i).map (inv (H'.opcyclesComparison c i K))) =
      ((H.mapHomologicalComplex c).map ((opcyclesSingleAdjunction C c i).unit.app K) ≫
          (singleMapHomologicalComplex H c i).hom.app (K.opcycles i) ≫
            (single D c i).map (inv (H.opcyclesComparison c i K))) ≫
        (single D c i).map (opcyclesMap ((e.hom.mapHomologicalComplex c).app K) i) := by
  rw [← opcyclesSingleAdjunction_unit_map_inv H' c i K,
    ← opcyclesSingleAdjunction_unit_map_inv H c i K]
  simpa using (opcyclesSingleAdjunction D c i).unit.naturality
    ((e.hom.mapHomologicalComplex c).app K)

/-- **The inverse coefficient square for inverse opcycles-unit transport.**
The inverse induced complex isomorphism gives the reverse square for
 the inverse transports of the opcycles-single unit at \(K\).
Source: derived here. -/
@[reassoc]
lemma opcyclesSingleAdjunction_unit_map_inv_natIso_inv
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [IsIso (H.opcyclesComparison c i K)] [IsIso (H'.opcyclesComparison c i K)] :
    (e.inv.mapHomologicalComplex c).app K ≫
        ((H.mapHomologicalComplex c).map ((opcyclesSingleAdjunction C c i).unit.app K) ≫
          (singleMapHomologicalComplex H c i).hom.app (K.opcycles i) ≫
            (single D c i).map (inv (H.opcyclesComparison c i K))) =
      ((H'.mapHomologicalComplex c).map ((opcyclesSingleAdjunction C c i).unit.app K) ≫
          (singleMapHomologicalComplex H' c i).hom.app (K.opcycles i) ≫
            (single D c i).map (inv (H'.opcyclesComparison c i K))) ≫
        (single D c i).map (opcyclesMap ((e.inv.mapHomologicalComplex c).app K) i) := by
  simpa using opcyclesSingleAdjunction_unit_map_inv_natIso_hom H' c i e.symm K

/-- **The forward coefficient square for inverse opcycles-counit transport.**
For \(e : H \cong H'\), invertible opcycles comparisons at
\(\operatorname{single}_i A\) make the coefficient components on its
opcycles and on \(A\) commute with the recovered counits.
Source: derived here. -/
@[reassoc]
lemma opcyclesSingleAdjunction_counit_map_inv_natIso_hom
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H') (A : C)
    [IsIso (H.opcyclesComparison c i ((single C c i).obj A))]
    [IsIso (H'.opcyclesComparison c i ((single C c i).obj A))] :
    e.hom.app (((single C c i).obj A).opcycles i) ≫
        (inv (H'.opcyclesComparison c i ((single C c i).obj A)) ≫
          opcyclesMap ((singleMapHomologicalComplex H' c i).hom.app A) i ≫
            (opcyclesSingleAdjunction D c i).counit.app (H'.obj A)) =
      (inv (H.opcyclesComparison c i ((single C c i).obj A)) ≫
          opcyclesMap ((singleMapHomologicalComplex H c i).hom.app A) i ≫
            (opcyclesSingleAdjunction D c i).counit.app (H.obj A)) ≫ e.hom.app A := by
  rw [opcyclesSingleAdjunction_counit_map_inv H' c i A,
    opcyclesSingleAdjunction_counit_map_inv H c i A]
  exact (e.hom.naturality ((opcyclesSingleAdjunction C c i).counit.app A)).symm

/-- **The inverse coefficient square for inverse opcycles-counit transport.**
The inverse coefficient components give the reverse square between the
recovered opcycles-single counits at \(A\).
Source: derived here. -/
@[reassoc]
lemma opcyclesSingleAdjunction_counit_map_inv_natIso_inv
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H') (A : C)
    [IsIso (H.opcyclesComparison c i ((single C c i).obj A))]
    [IsIso (H'.opcyclesComparison c i ((single C c i).obj A))] :
    e.inv.app (((single C c i).obj A).opcycles i) ≫
        (inv (H.opcyclesComparison c i ((single C c i).obj A)) ≫
          opcyclesMap ((singleMapHomologicalComplex H c i).hom.app A) i ≫
            (opcyclesSingleAdjunction D c i).counit.app (H.obj A)) =
      (inv (H'.opcyclesComparison c i ((single C c i).obj A)) ≫
          opcyclesMap ((singleMapHomologicalComplex H' c i).hom.app A) i ≫
            (opcyclesSingleAdjunction D c i).counit.app (H'.obj A)) ≫ e.inv.app A := by
  simpa using opcyclesSingleAdjunction_counit_map_inv_natIso_hom H' c i e.symm A

end HomologicalComplex
