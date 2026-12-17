/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SingleAdjunctionCoefficient
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesCoefficientIso
public import MathlibExt.Algebra.Homology.HomologicalComplex.OpcyclesCoefficientIso

/-!
**Inverse coefficient transport for the native single adjunction readers.**

Let \(H : C \to D\) preserve zero morphisms, let \(c\) be a complex
shape with decidable equality on its indices, and let \(i\) be an index.
The native reader of a map from the single complex on \(A\) to \(K\)
lands in \(Z_i K\). The native reader of a map from \(K\) to the
single complex on \(A\) starts at \(\operatorname{Op}_i K\).
When the corresponding local comparisons are invertible, their inverses
recover the images of these readers under \(H\). Naturally isomorphic
coefficient functors give compatible recovered readers.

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

/-- **Recovery of the reader of a mapped single-source morphism.**
Let \(f : \operatorname{single}_i A \to K\). If the cycles
comparison for \(H\) at \(K\) is invertible, reading the mapped
single-source morphism and composing with that inverse gives
\(H\) of the original native reader.
Source: derived here. -/
@[reassoc]
lemma fromSingleCyclesEquiv_map_inv
    (A : C) (K : HomologicalComplex C c) (f : (single C c i).obj A ⟶ K)
    [IsIso (H.cyclesComparison c i K)] :
    fromSingleCyclesEquiv D c i (H.obj A) ((H.mapHomologicalComplex c).obj K)
        ((singleMapHomologicalComplex H c i).inv.app A ≫
          (H.mapHomologicalComplex c).map f) ≫ inv (H.cyclesComparison c i K) =
      H.map (fromSingleCyclesEquiv C c i A K f) := by
  rw [← fromSingleCyclesEquiv_map H c i A K f]
  simp [Category.assoc]

/-- **Recovery of the reader of a mapped single-target morphism.**
Let \(f : K \to \operatorname{single}_i A\). If the opcycles
comparison for \(H\) at \(K\) is invertible, its inverse followed by
 the reader of the mapped single-target morphism gives \(H\) of the
original native reader.
Source: derived here. -/
@[reassoc]
lemma toSingleOpcyclesEquiv_symm_map_inv
    (A : C) (K : HomologicalComplex C c) (f : K ⟶ (single C c i).obj A)
    [IsIso (H.opcyclesComparison c i K)] :
    inv (H.opcyclesComparison c i K) ≫
        (toSingleOpcyclesEquiv D c i ((H.mapHomologicalComplex c).obj K) (H.obj A)).symm
          ((H.mapHomologicalComplex c).map f ≫
            (singleMapHomologicalComplex H c i).hom.app A) =
      H.map ((toSingleOpcyclesEquiv C c i K A).symm f) := by
  rw [toSingleOpcyclesEquiv_symm_map H c i A K f]
  simp [Category.assoc]

/-- **Recovery of a cycles morphism through the native correspondence.**
For \(f : A \to Z_i K\), form the native single-source morphism
corresponding to \(f\), map it under \(H\), and read it in \(D\).
The inverse cycles comparison recovers \(Hf\).
Source: derived here. -/
@[reassoc]
lemma fromSingleCyclesEquiv_symm_map_inv
    (A : C) (K : HomologicalComplex C c) (f : A ⟶ K.cycles i)
    [IsIso (H.cyclesComparison c i K)] :
    fromSingleCyclesEquiv D c i (H.obj A) ((H.mapHomologicalComplex c).obj K)
        ((singleMapHomologicalComplex H c i).inv.app A ≫
          (H.mapHomologicalComplex c).map ((fromSingleCyclesEquiv C c i A K).symm f)) ≫
        inv (H.cyclesComparison c i K) = H.map f := by
  simpa using fromSingleCyclesEquiv_map_inv H c i A K
    ((fromSingleCyclesEquiv C c i A K).symm f)

/-- **Recovery of an opcycles morphism through the native correspondence.**
For \(f : \operatorname{Op}_i K \to A\), form its native
single-target morphism and map it under \(H\). Reading that morphism
and precomposing with the inverse opcycles comparison recovers \(Hf\).
Source: derived here. -/
@[reassoc]
lemma toSingleOpcyclesEquiv_map_inv
    (A : C) (K : HomologicalComplex C c) (f : K.opcycles i ⟶ A)
    [IsIso (H.opcyclesComparison c i K)] :
    inv (H.opcyclesComparison c i K) ≫
        (toSingleOpcyclesEquiv D c i ((H.mapHomologicalComplex c).obj K) (H.obj A)).symm
          ((H.mapHomologicalComplex c).map (toSingleOpcyclesEquiv C c i K A f) ≫
            (singleMapHomologicalComplex H c i).hom.app A) = H.map f := by
  simpa using toSingleOpcyclesEquiv_symm_map_inv H c i A K
    (toSingleOpcyclesEquiv C c i K A f)

/-- **The forward coefficient square for recovered single-source readers.**
Let \(e : H \cong H'\) and \(f : \operatorname{single}_i A \to K\),
and suppose both cycles comparisons at \(K\) are invertible. The
component \(e_A\) and the component \(e_{Z_i K}\) give the naturality
square between the two recovered mapped-single readers.
Source: derived here. -/
@[reassoc]
lemma fromSingleCyclesEquiv_map_inv_natIso_hom
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (A : C) (K : HomologicalComplex C c) (f : (single C c i).obj A ⟶ K)
    [IsIso (H.cyclesComparison c i K)] [IsIso (H'.cyclesComparison c i K)] :
    e.hom.app A ≫
        (fromSingleCyclesEquiv D c i (H'.obj A) ((H'.mapHomologicalComplex c).obj K)
          ((singleMapHomologicalComplex H' c i).inv.app A ≫
            (H'.mapHomologicalComplex c).map f) ≫ inv (H'.cyclesComparison c i K)) =
      (fromSingleCyclesEquiv D c i (H.obj A) ((H.mapHomologicalComplex c).obj K)
          ((singleMapHomologicalComplex H c i).inv.app A ≫
            (H.mapHomologicalComplex c).map f) ≫ inv (H.cyclesComparison c i K)) ≫
        e.hom.app (K.cycles i) := by
  rw [fromSingleCyclesEquiv_map_inv H' c i A K f,
    fromSingleCyclesEquiv_map_inv H c i A K f]
  exact (e.hom.naturality (fromSingleCyclesEquiv C c i A K f)).symm

/-- **The inverse coefficient square for recovered single-source readers.**
For the same \(e\) and \(f\), the components \(e_A^{-1}\) and
\(e_{Z_i K}^{-1}\) give the reverse square between the recovered
mapped-single readers.
Source: derived here. -/
@[reassoc]
lemma fromSingleCyclesEquiv_map_inv_natIso_inv
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (A : C) (K : HomologicalComplex C c) (f : (single C c i).obj A ⟶ K)
    [IsIso (H.cyclesComparison c i K)] [IsIso (H'.cyclesComparison c i K)] :
    e.inv.app A ≫
        (fromSingleCyclesEquiv D c i (H.obj A) ((H.mapHomologicalComplex c).obj K)
          ((singleMapHomologicalComplex H c i).inv.app A ≫
            (H.mapHomologicalComplex c).map f) ≫ inv (H.cyclesComparison c i K)) =
      (fromSingleCyclesEquiv D c i (H'.obj A) ((H'.mapHomologicalComplex c).obj K)
          ((singleMapHomologicalComplex H' c i).inv.app A ≫
            (H'.mapHomologicalComplex c).map f) ≫ inv (H'.cyclesComparison c i K)) ≫
        e.inv.app (K.cycles i) := by
  simpa using fromSingleCyclesEquiv_map_inv_natIso_hom H' c i e.symm A K f

/-- **The forward coefficient square for recovered single-target readers.**
For \(e : H \cong H'\) and \(f : K \to \operatorname{single}_i A\),
assume both opcycles comparisons are invertible. The components
\(e_{\operatorname{Op}_i K}\) and \(e_A\) commute with the two
recovered native readers.
Source: derived here. -/
@[reassoc]
lemma toSingleOpcyclesEquiv_symm_map_inv_natIso_hom
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (A : C) (K : HomologicalComplex C c) (f : K ⟶ (single C c i).obj A)
    [IsIso (H.opcyclesComparison c i K)] [IsIso (H'.opcyclesComparison c i K)] :
    e.hom.app (K.opcycles i) ≫
        (inv (H'.opcyclesComparison c i K) ≫
          (toSingleOpcyclesEquiv D c i ((H'.mapHomologicalComplex c).obj K) (H'.obj A)).symm
            ((H'.mapHomologicalComplex c).map f ≫
              (singleMapHomologicalComplex H' c i).hom.app A)) =
      (inv (H.opcyclesComparison c i K) ≫
          (toSingleOpcyclesEquiv D c i ((H.mapHomologicalComplex c).obj K) (H.obj A)).symm
            ((H.mapHomologicalComplex c).map f ≫
              (singleMapHomologicalComplex H c i).hom.app A)) ≫ e.hom.app A := by
  rw [toSingleOpcyclesEquiv_symm_map_inv H' c i A K f,
    toSingleOpcyclesEquiv_symm_map_inv H c i A K f]
  exact (e.hom.naturality ((toSingleOpcyclesEquiv C c i K A).symm f)).symm

/-- **The inverse coefficient square for recovered single-target readers.**
The inverse components of \(e : H \cong H'\) give the reverse
naturality square for the recovered readers of
\(f : K \to \operatorname{single}_i A\).
Source: derived here. -/
@[reassoc]
lemma toSingleOpcyclesEquiv_symm_map_inv_natIso_inv
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (A : C) (K : HomologicalComplex C c) (f : K ⟶ (single C c i).obj A)
    [IsIso (H.opcyclesComparison c i K)] [IsIso (H'.opcyclesComparison c i K)] :
    e.inv.app (K.opcycles i) ≫
        (inv (H.opcyclesComparison c i K) ≫
          (toSingleOpcyclesEquiv D c i ((H.mapHomologicalComplex c).obj K) (H.obj A)).symm
            ((H.mapHomologicalComplex c).map f ≫
              (singleMapHomologicalComplex H c i).hom.app A)) =
      (inv (H'.opcyclesComparison c i K) ≫
          (toSingleOpcyclesEquiv D c i ((H'.mapHomologicalComplex c).obj K) (H'.obj A)).symm
            ((H'.mapHomologicalComplex c).map f ≫
              (singleMapHomologicalComplex H' c i).hom.app A)) ≫ e.inv.app A := by
  simpa using toSingleOpcyclesEquiv_symm_map_inv_natIso_hom H' c i e.symm A K f

end HomologicalComplex
