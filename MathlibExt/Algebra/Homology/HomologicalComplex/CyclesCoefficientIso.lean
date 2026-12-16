/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesFunctorComparison
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
**Cycles and natural isomorphisms of coefficient functors.**

Let \(C\) and \(D\) be categories with zero morphisms and native homology,
let \(c\) be a complex shape, and let \(i\) be an index. A natural
isomorphism \(e : H \cong H'\) between functors preserving zero morphisms
identifies their native cycles comparison squares. The results below
record the inverse square, its compatibility with the cycles inclusion,
and transport of preservation of the particular outgoing kernel of a
complex. The kernel hypotheses refer to that complex and index.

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

/-- **The inverse coefficient square for cycles.**
For a natural isomorphism \(e : H \cong H'\) and a complex \(K\), the
component of \(e^{-1}\) on \(Z_i K\) commutes with the two cycles
comparisons and the cycles map of the induced inverse complex morphism.
Source: derived here. -/
@[reassoc]
lemma cyclesComparison_natIso_inv
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c) :
    e.inv.app (K.cycles i) ≫ H.cyclesComparison c i K =
      H'.cyclesComparison c i K ≫
        cyclesMap ((e.inv.mapHomologicalComplex c).app K) i := by
  simpa using H'.cyclesComparison_natTrans c i e.inv K

/-- **Reconstruction of a cycles comparison along an isomorphism.**
For \(e : H \cong H'\), the comparison for \(H'\) is the composite of
 the inverse coefficient component, the comparison for \(H\), and the
cycles map of the induced complex isomorphism.
Source: derived here. -/
lemma cyclesComparison_eq_natIso
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c) :
    H'.cyclesComparison c i K =
      e.inv.app (K.cycles i) ≫ H.cyclesComparison c i K ≫
        cyclesMap ((e.hom.mapHomologicalComplex c).app K) i := by
  calc
    H'.cyclesComparison c i K =
        e.inv.app (K.cycles i) ≫
          (e.hom.app (K.cycles i) ≫ H'.cyclesComparison c i K) := by
      simp [Category.assoc]
    _ = e.inv.app (K.cycles i) ≫
        (H.cyclesComparison c i K ≫
          cyclesMap ((e.hom.mapHomologicalComplex c).app K) i) := by
      rw [H.cyclesComparison_natTrans c i e.hom K]
    _ = _ := by simp only [Category.assoc]

/-- **Invertibility of cycles comparisons is invariant under coefficients.**
If the comparison for \(H\) at \(K\) is an isomorphism and
\(e : H \cong H'\), then the comparison for \(H'\) at \(K\) is also
an isomorphism. The induced complex isomorphism is the native image of
\(e\), and its cycles map is invertible.
Source: derived here. -/
lemma cyclesComparison_isIso_of_natIso
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c) [IsIso (H.cyclesComparison c i K)] :
    IsIso (H'.cyclesComparison c i K) := by
  letI : IsIso (cyclesMap ((e.hom.mapHomologicalComplex c).app K) i) := by
    change IsIso ((cyclesFunctor D c i).map ((e.mapHomologicalComplex c).hom.app K))
    infer_instance
  rw [H.cyclesComparison_eq_natIso c i e K]
  infer_instance

/-- **Equivalence of invertibility for naturally isomorphic coefficients.**
For a complex \(K\) and a natural isomorphism \(e : H \cong H'\),
either cycles comparison is invertible precisely when the other one is.
Source: derived here. -/
lemma cyclesComparison_isIso_iff_of_natIso
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c) :
    IsIso (H.cyclesComparison c i K) ↔ IsIso (H'.cyclesComparison c i K) := by
  constructor
  · intro h
    letI := h
    exact H.cyclesComparison_isIso_of_natIso c i e K
  · intro h
    letI := h
    exact H'.cyclesComparison_isIso_of_natIso c i e.symm K

/-- **Transport of the outgoing kernel hypothesis.**
Let \(d_i : K_i \to K_{c.\mathrm{next}(i)}\) be the outgoing
 differential of \(K\). If \(H\) preserves the limit of the parallel
pair \((d_i,0)\), then a naturally isomorphic functor \(H'\) preserves
that same limit.
Source: derived here. -/
lemma preservesCyclesKernel_of_natIso
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [PreservesLimit (parallelPair (K.d i (c.next i)) 0) H] :
    PreservesLimit (parallelPair (K.d i (c.next i)) 0) H' :=
  preservesLimit_of_natIso (parallelPair (K.d i (c.next i)) 0) e

/-- **A target cycles comparison from a source kernel hypothesis.**
For \(e : H \cong H'\), preservation by \(H\) of the actual outgoing
kernel diagram of \(K\) makes the cycles comparison for \(H'\)
invertible. This uses the transported local limit hypothesis.
Source: derived here. -/
lemma cyclesComparison_isIso_of_natIso_preservesKernel
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [PreservesLimit (parallelPair (K.d i (c.next i)) 0) H] :
    IsIso (H'.cyclesComparison c i K) := by
  letI : PreservesLimit (parallelPair (K.d i (c.next i)) 0) H' :=
    H.preservesCyclesKernel_of_natIso c i e K
  exact H'.cyclesComparison_isIso_of_preservesKernel c i K

/-- **The inverse comparison recovers the cycles inclusion.**
When the comparison \(H(Z_i K) \to Z_i(HK)\) is invertible, its inverse
followed by \(H\) of the cycles inclusion is the native cycles
inclusion of the mapped complex.
Source: derived here. -/
@[reassoc (attr := simp)]
lemma cyclesComparison_inv_map_iCycles
    (K : HomologicalComplex C c) [IsIso (H.cyclesComparison c i K)] :
    inv (H.cyclesComparison c i K) ≫ H.map (K.iCycles i) =
      ((H.mapHomologicalComplex c).obj K).iCycles i := by
  rw [← H.cyclesComparison_iCycles c i K]
  simp [Category.assoc]

/-- **Naturality of the inverse cycles comparison.**
For a complex morphism \(f : K \to L\), suppose that the comparisons
for \(H\) at both \(K\) and \(L\) are invertible. The inverse
comparisons then commute with the cycles maps of \(f\) and \(Hf\).
Source: derived here. -/
@[reassoc]
lemma cyclesComparison_inv_naturality
    (K L : HomologicalComplex C c) (f : K ⟶ L)
    [IsIso (H.cyclesComparison c i K)] [IsIso (H.cyclesComparison c i L)] :
    cyclesMap ((H.mapHomologicalComplex c).map f) i ≫
        inv (H.cyclesComparison c i L) =
      inv (H.cyclesComparison c i K) ≫ H.map (cyclesMap f i) := by
  apply (cancel_mono (H.cyclesComparison c i L)).1
  calc
    (cyclesMap ((H.mapHomologicalComplex c).map f) i ≫
        inv (H.cyclesComparison c i L)) ≫ H.cyclesComparison c i L =
        cyclesMap ((H.mapHomologicalComplex c).map f) i := by
      simp [Category.assoc]
    _ = inv (H.cyclesComparison c i K) ≫
        (H.cyclesComparison c i K ≫
          cyclesMap ((H.mapHomologicalComplex c).map f) i) := by
      simp [Category.assoc]
    _ = inv (H.cyclesComparison c i K) ≫
        (H.map (cyclesMap f i) ≫ H.cyclesComparison c i L) := by
      rw [H.cyclesComparison_naturality c i K L f]
    _ = (inv (H.cyclesComparison c i K) ≫ H.map (cyclesMap f i)) ≫
        H.cyclesComparison c i L := by
      simp only [Category.assoc]

/-- **The inverse cycles square for the forward coefficient component.**
For \(e : H \cong H'\), assume the two comparisons at \(K\) are
invertible. The cycles map of \(e_K\) followed by the inverse
comparison for \(H'\) equals the inverse comparison for \(H\)
followed by \(e_{Z_i K}\).
Source: derived here. -/
@[reassoc]
lemma cyclesComparison_inv_natIso_hom
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [IsIso (H.cyclesComparison c i K)] [IsIso (H'.cyclesComparison c i K)] :
    cyclesMap ((e.hom.mapHomologicalComplex c).app K) i ≫
        inv (H'.cyclesComparison c i K) =
      inv (H.cyclesComparison c i K) ≫ e.hom.app (K.cycles i) := by
  apply (cancel_mono (H'.cyclesComparison c i K)).1
  calc
    (cyclesMap ((e.hom.mapHomologicalComplex c).app K) i ≫
        inv (H'.cyclesComparison c i K)) ≫ H'.cyclesComparison c i K =
        cyclesMap ((e.hom.mapHomologicalComplex c).app K) i := by
      simp [Category.assoc]
    _ = inv (H.cyclesComparison c i K) ≫
        (H.cyclesComparison c i K ≫
          cyclesMap ((e.hom.mapHomologicalComplex c).app K) i) := by
      simp [Category.assoc]
    _ = inv (H.cyclesComparison c i K) ≫
        (e.hom.app (K.cycles i) ≫ H'.cyclesComparison c i K) := by
      rw [H.cyclesComparison_natTrans c i e.hom K]
    _ = (inv (H.cyclesComparison c i K) ≫ e.hom.app (K.cycles i)) ≫
        H'.cyclesComparison c i K := by
      simp only [Category.assoc]

/-- **The inverse cycles square for the inverse coefficient component.**
For \(e : H \cong H'\), invertibility of both comparisons at \(K\)
also gives the corresponding square for \(e_K^{-1}\).
Source: derived here. -/
@[reassoc]
lemma cyclesComparison_inv_natIso_inv
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [IsIso (H.cyclesComparison c i K)] [IsIso (H'.cyclesComparison c i K)] :
    cyclesMap ((e.inv.mapHomologicalComplex c).app K) i ≫
        inv (H.cyclesComparison c i K) =
      inv (H'.cyclesComparison c i K) ≫ e.inv.app (K.cycles i) := by
  simpa using H'.cyclesComparison_inv_natIso_hom c i e.symm K

/-- **Reconstruction of the inverse cycles comparison.**
For \(e : H \cong H'\) and invertible comparisons at \(K\), the
inverse comparison for \(H'\) is obtained from the cycles map of
\(e_K^{-1}\), the inverse comparison for \(H\), and
\(e_{Z_i K}\).
Source: derived here. -/
lemma cyclesComparison_inv_eq_natIso
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [IsIso (H.cyclesComparison c i K)] [IsIso (H'.cyclesComparison c i K)] :
    inv (H'.cyclesComparison c i K) =
      cyclesMap ((e.inv.mapHomologicalComplex c).app K) i ≫
        inv (H.cyclesComparison c i K) ≫ e.hom.app (K.cycles i) := by
  calc
    inv (H'.cyclesComparison c i K) =
        (inv (H'.cyclesComparison c i K) ≫ e.inv.app (K.cycles i)) ≫
          e.hom.app (K.cycles i) := by
      simp [Category.assoc]
    _ = (cyclesMap ((e.inv.mapHomologicalComplex c).app K) i ≫
        inv (H.cyclesComparison c i K)) ≫ e.hom.app (K.cycles i) := by
      rw [← H.cyclesComparison_inv_natIso_inv c i e K]
    _ = _ := by simp only [Category.assoc]

/-- **Reconstruction in the opposite coefficient direction.**
For the same \(e\) and \(K\), the inverse comparison for \(H\) is
obtained using \(e_K\), the inverse comparison for \(H'\), and
\(e_{Z_i K}^{-1}\).
Source: derived here. -/
lemma cyclesComparison_inv_eq_natIso_symm
    {H' : C ⥤ D} [H'.PreservesZeroMorphisms] (e : H ≅ H')
    (K : HomologicalComplex C c)
    [IsIso (H.cyclesComparison c i K)] [IsIso (H'.cyclesComparison c i K)] :
    inv (H.cyclesComparison c i K) =
      cyclesMap ((e.hom.mapHomologicalComplex c).app K) i ≫
        inv (H'.cyclesComparison c i K) ≫ e.inv.app (K.cycles i) := by
  simpa using H'.cyclesComparison_inv_eq_natIso c i e.symm K

end CategoryTheory.Functor
