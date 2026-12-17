/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.OpcyclesFunctorComparison
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
**Opcycles and natural isomorphisms of coefficient functors.**

Let \(C\) and \(D\) be categories with zero morphisms and native homology,
let \(c\) be a complex shape, and let \(i\) be an index. For naturally
isomorphic functors \(H\) and \(H'\) preserving zero morphisms, the native
incoming-cokernel comparisons determine inverse coefficient squares.
Preservation of the incoming cokernel diagram of a particular complex
transports from \(H\) to \(H'\).

Source: derived here.
-/

@[expose] public noncomputable section

universe v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
  [CategoryWithHomology C]
variable {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]
  [CategoryWithHomology D]
variable {ι : Type*} (H : C ⥤ D) [H.PreservesZeroMorphisms]
  (c : ComplexShape ι) (i : ι)

/-- **The inverse coefficient square for opcycles.**
For \(e : H \cong H'\) and a complex \(K\), the opcycles map of the
inverse induced complex morphism commutes with the two opcycles
comparisons and \(e^{-1}_{\operatorname{Op}_i K}\).
Source: derived here. -/
@[reassoc]
lemma opcyclesComparison_natIso_inv
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c) :
    opcyclesMap ((e.inv.mapHomologicalComplex c).app K) i ≫
        H.opcyclesComparison c i K =
      H'.opcyclesComparison c i K ≫ e.inv.app (K.opcycles i) := by
  simpa using H'.opcyclesComparison_natTrans c i e.inv K

/-- **Reconstruction of an opcycles comparison along an isomorphism.**
For \(e : H \cong H'\), the comparison for \(H'\) is obtained from
 the opcycles map of the inverse complex isomorphism, the comparison for
\(H\), and \(e_{\operatorname{Op}_i K}\).
Source: derived here. -/
lemma opcyclesComparison_eq_natIso
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c) :
    H'.opcyclesComparison c i K =
      opcyclesMap ((e.inv.mapHomologicalComplex c).app K) i ≫
        H.opcyclesComparison c i K ≫ e.hom.app (K.opcycles i) := by
  calc
    H'.opcyclesComparison c i K =
        (H'.opcyclesComparison c i K ≫ e.inv.app (K.opcycles i)) ≫
          e.hom.app (K.opcycles i) := by
      simp [Category.assoc]
    _ = (opcyclesMap ((e.inv.mapHomologicalComplex c).app K) i ≫
        H.opcyclesComparison c i K) ≫ e.hom.app (K.opcycles i) := by
      rw [← H.opcyclesComparison_natIso_inv c i e K]
    _ = _ := by simp only [Category.assoc]

/-- **Invertibility of opcycles comparisons is invariant under coefficients.**
If \(e : H \cong H'\) and the opcycles comparison for \(H\) at
\(K\) is invertible, then the comparison for \(H'\) is invertible.
The inverse component of the native induced complex isomorphism has an
invertible opcycles map.
Source: derived here. -/
lemma opcyclesComparison_isIso_of_natIso
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c) [IsIso (H.opcyclesComparison c i K)] :
    IsIso (H'.opcyclesComparison c i K) := by
  letI : IsIso (opcyclesMap ((e.inv.mapHomologicalComplex c).app K) i) := by
    change IsIso ((opcyclesFunctor D c i).map ((e.mapHomologicalComplex c).inv.app K))
    infer_instance
  rw [H.opcyclesComparison_eq_natIso c i e K]
  infer_instance

/-- **Equivalence of invertibility for naturally isomorphic coefficients.**
For \(e : H \cong H'\) and a complex \(K\), the two native opcycles
comparisons are simultaneously invertible.
Source: derived here. -/
lemma opcyclesComparison_isIso_iff_of_natIso
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c) :
    IsIso (H.opcyclesComparison c i K) ↔ IsIso (H'.opcyclesComparison c i K) := by
  constructor
  · intro h
    letI := h
    exact H.opcyclesComparison_isIso_of_natIso c i e K
  · intro h
    letI := h
    exact H'.opcyclesComparison_isIso_of_natIso c i e.symm K

/-- **Transport of the incoming cokernel hypothesis.**
Let \(d_{\mathrm{prev}(i),i}\) be the incoming differential of \(K\).
If \(H\) preserves the colimit of the parallel pair
\((d_{\mathrm{prev}(i),i},0)\), then every naturally isomorphic functor
\(H'\) preserves that same colimit.
Source: derived here. -/
lemma preservesOpcyclesCokernel_of_natIso
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [PreservesColimit (parallelPair (K.d (c.prev i) i) 0) H] :
    PreservesColimit (parallelPair (K.d (c.prev i) i) 0) H' :=
  preservesColimit_of_natIso (parallelPair (K.d (c.prev i) i) 0) e

/-- **A target opcycles comparison from a source cokernel hypothesis.**
For \(e : H \cong H'\), preservation by \(H\) of the actual incoming
cokernel diagram of \(K\) makes the opcycles comparison for \(H'\)
invertible, using the transported local colimit hypothesis.
Source: derived here. -/
lemma opcyclesComparison_isIso_of_natIso_preservesCokernel
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [PreservesColimit (parallelPair (K.d (c.prev i) i) 0) H] :
    IsIso (H'.opcyclesComparison c i K) := by
  letI : PreservesColimit (parallelPair (K.d (c.prev i) i) 0) H' :=
    H.preservesOpcyclesCokernel_of_natIso c i e K
  exact H'.opcyclesComparison_isIso_of_preservesCokernel c i K

/-- **The inverse comparison recovers the opcycles projection.**
When the native comparison \(\operatorname{Op}_i(HK) \to
H(\operatorname{Op}_i K)\) is invertible, \(H\) of the original
projection followed by its inverse is the projection of the mapped
complex.
Source: derived here. -/
@[reassoc (attr := simp)]
lemma map_pOpcycles_opcyclesComparison_inv
    (K : HomologicalComplex C c) [IsIso (H.opcyclesComparison c i K)] :
    H.map (K.pOpcycles i) ≫ inv (H.opcyclesComparison c i K) =
      ((H.mapHomologicalComplex c).obj K).pOpcycles i := by
  rw [← H.pOpcycles_opcyclesComparison c i K]
  simp [Category.assoc]

/-- **Naturality of the inverse opcycles comparison.**
For \(f : K \to L\), assume the comparisons for \(H\) at \(K\)
and \(L\) are invertible. Their inverses commute with the opcycles
maps of \(f\) and its image under \(H\).
Source: derived here. -/
@[reassoc]
lemma opcyclesComparison_inv_naturality
    (K L : HomologicalComplex C c) (f : K ⟶ L)
    [IsIso (H.opcyclesComparison c i K)] [IsIso (H.opcyclesComparison c i L)] :
    H.map (opcyclesMap f i) ≫ inv (H.opcyclesComparison c i L) =
      inv (H.opcyclesComparison c i K) ≫
        opcyclesMap ((H.mapHomologicalComplex c).map f) i := by
  apply (cancel_epi (H.opcyclesComparison c i K)).1
  calc
    H.opcyclesComparison c i K ≫
        (H.map (opcyclesMap f i) ≫ inv (H.opcyclesComparison c i L)) =
        (H.opcyclesComparison c i K ≫ H.map (opcyclesMap f i)) ≫
          inv (H.opcyclesComparison c i L) := by
      simp only [Category.assoc]
    _ = (opcyclesMap ((H.mapHomologicalComplex c).map f) i ≫
        H.opcyclesComparison c i L) ≫ inv (H.opcyclesComparison c i L) := by
      rw [H.opcyclesComparison_naturality c i K L f]
    _ = opcyclesMap ((H.mapHomologicalComplex c).map f) i := by
      simp [Category.assoc]
    _ = H.opcyclesComparison c i K ≫
        (inv (H.opcyclesComparison c i K) ≫
          opcyclesMap ((H.mapHomologicalComplex c).map f) i) := by
      simp [Category.assoc]

/-- **The inverse opcycles square for the forward coefficient component.**
For \(e : H \cong H'\), invertible comparisons at \(K\) identify
\(e_{\operatorname{Op}_i K}\) followed by the inverse comparison for
\(H'\) with the inverse comparison for \(H\) followed by the opcycles
map of \(e_K\).
Source: derived here. -/
@[reassoc]
lemma opcyclesComparison_inv_natIso_hom
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [IsIso (H.opcyclesComparison c i K)] [IsIso (H'.opcyclesComparison c i K)] :
    e.hom.app (K.opcycles i) ≫ inv (H'.opcyclesComparison c i K) =
      inv (H.opcyclesComparison c i K) ≫
        opcyclesMap ((e.hom.mapHomologicalComplex c).app K) i := by
  apply (cancel_epi (H.opcyclesComparison c i K)).1
  calc
    H.opcyclesComparison c i K ≫
        (e.hom.app (K.opcycles i) ≫ inv (H'.opcyclesComparison c i K)) =
        (H.opcyclesComparison c i K ≫ e.hom.app (K.opcycles i)) ≫
          inv (H'.opcyclesComparison c i K) := by
      simp only [Category.assoc]
    _ = (opcyclesMap ((e.hom.mapHomologicalComplex c).app K) i ≫
        H'.opcyclesComparison c i K) ≫ inv (H'.opcyclesComparison c i K) := by
      rw [H.opcyclesComparison_natTrans c i e.hom K]
    _ = opcyclesMap ((e.hom.mapHomologicalComplex c).app K) i := by
      simp [Category.assoc]
    _ = H.opcyclesComparison c i K ≫
        (inv (H.opcyclesComparison c i K) ≫
          opcyclesMap ((e.hom.mapHomologicalComplex c).app K) i) := by
      simp [Category.assoc]

/-- **The inverse opcycles square for the inverse coefficient component.**
For \(e : H \cong H'\), invertible comparisons at \(K\) give the
 dual inverse square for \(e^{-1}_{\operatorname{Op}_i K}\).
Source: derived here. -/
@[reassoc]
lemma opcyclesComparison_inv_natIso_inv
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [IsIso (H.opcyclesComparison c i K)] [IsIso (H'.opcyclesComparison c i K)] :
    e.inv.app (K.opcycles i) ≫ inv (H.opcyclesComparison c i K) =
      inv (H'.opcyclesComparison c i K) ≫
        opcyclesMap ((e.inv.mapHomologicalComplex c).app K) i := by
  simpa using H'.opcyclesComparison_inv_natIso_hom c i e.symm K

/-- **Reconstruction of the inverse opcycles comparison.**
For \(e : H \cong H'\) and invertible comparisons at \(K\), the
inverse comparison for \(H'\) factors through
\(e^{-1}_{\operatorname{Op}_i K}\), the inverse comparison for \(H\),
and the opcycles map of \(e_K\).
Source: derived here. -/
lemma opcyclesComparison_inv_eq_natIso
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [IsIso (H.opcyclesComparison c i K)] [IsIso (H'.opcyclesComparison c i K)] :
    inv (H'.opcyclesComparison c i K) =
      e.inv.app (K.opcycles i) ≫ inv (H.opcyclesComparison c i K) ≫
        opcyclesMap ((e.hom.mapHomologicalComplex c).app K) i := by
  calc
    inv (H'.opcyclesComparison c i K) =
        e.inv.app (K.opcycles i) ≫
          (e.hom.app (K.opcycles i) ≫ inv (H'.opcyclesComparison c i K)) := by
      simp [Category.assoc]
    _ = e.inv.app (K.opcycles i) ≫
        (inv (H.opcyclesComparison c i K) ≫
          opcyclesMap ((e.hom.mapHomologicalComplex c).app K) i) := by
      rw [H.opcyclesComparison_inv_natIso_hom c i e K]
    _ = _ := by simp only [Category.assoc]

/-- **Reconstruction in the opposite coefficient direction.**
For the same \(e\) and \(K\), the inverse comparison for \(H\) uses
\(e_{\operatorname{Op}_i K}\), the inverse comparison for \(H'\), and
 the opcycles map of \(e_K^{-1}\).
Source: derived here. -/
lemma opcyclesComparison_inv_eq_natIso_symm
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [IsIso (H.opcyclesComparison c i K)] [IsIso (H'.opcyclesComparison c i K)] :
    inv (H.opcyclesComparison c i K) =
      e.hom.app (K.opcycles i) ≫ inv (H'.opcyclesComparison c i K) ≫
        opcyclesMap ((e.inv.mapHomologicalComplex c).app K) i := by
  simpa using H'.opcyclesComparison_inv_eq_natIso c i e.symm K

end CategoryTheory.Functor
