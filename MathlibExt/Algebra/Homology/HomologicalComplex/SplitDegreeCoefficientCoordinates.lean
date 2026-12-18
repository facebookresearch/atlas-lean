/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitCycleKernelCoefficients
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitDegreeImages
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Finite coefficient coordinates of the actual degree decomposition

For a complex \(K\) with splitting \(s\), the existing native degree
decomposition is
\(K_i\cong(\ker\pi_i\oplus H_i(K))\oplus\operatorname{coker}\iota_i\).
The two split sequences earn individual preservation of the boundary kernel
and outgoing cokernel under any additive \(F:C\to D\) between abelian
categories.

Apply the existing decomposition, native finite-biproduct comparisons, and
the earned individual kernel/cokernel comparisons. This produces actual
coefficient coordinates
\(F(K_i)\cong(\ker(F\pi_i)\oplus F(H_i(K)))\oplus
\operatorname{coker}(F\iota_i)\). The original coefficient projections are
retained; neither a new degree decomposition nor global exactness is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex.Splitting

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I} {K : HomologicalComplex C c}

/-- **The original outgoing split pair earns its individual cokernel preservation.**
For abelian \(C,D\), arbitrary \(K,s,i\), and additive \(F:C\to D\),
the original split cycle/image sequence earns preservation of the cokernel
diagram \((\iota_i,0)\). The inclusion is the native cycle inclusion of \(K\).

Source: derived here. -/
theorem preservesCokernel_iCycles (s : Splitting K) (F : C ⥤ D) [F.Additive] (i : I) :
    PreservesColimit (parallelPair (K.iCycles i) 0) F :=
  (s.outgoingImageSequenceSplitting i).preservesCokernel_of_splitPair F

/-- **The outgoing cokernel has its native additive coefficient iso.** For
abelian \(C,D\), actual \(K,s,i\), and additive \(F\), the earned native
comparison is \(F(\operatorname{coker}\iota_i)\cong
\operatorname{coker}(F\iota_i)\), with the original chosen cokernel objects.

Source: derived here. -/
def outgoingCokernelCoefficientIso (s : Splitting K) (F : C ⥤ D) [F.Additive] (i : I) :
    F.obj (cokernel (K.iCycles i)) ≅ cokernel (F.map (K.iCycles i)) := by
  letI := s.preservesCokernel_iCycles F i
  exact PreservesCokernel.iso F _

/-- **The outgoing coefficient iso preserves the original cokernel projection.**
For the actual \(K,s,F,i\), the original maps satisfy
\(u_{F,i}F(q_i)=q_{F\iota_i}\), where \(q_i\) is the chosen cokernel projection.

Source: derived here. -/
@[reassoc]
theorem outgoingCokernelCoefficientIso_projection (s : Splitting K)
    (F : C ⥤ D) [F.Additive] (i : I) :
    F.map (cokernel.π (K.iCycles i)) ≫ (s.outgoingCokernelCoefficientIso F i).hom =
      cokernel.π (F.map (K.iCycles i)) := by
  letI := s.preservesCokernel_iCycles F i
  exact PreservesCokernel.π_iso_hom F _

private def nativeNestedBiprodCoefficientIso (F : C ⥤ D) [F.Additive] (A B O : C) :
    F.obj ((A ⊞ B) ⊞ O) ≅ (F.obj A ⊞ F.obj B) ⊞ F.obj O :=
  F.mapBiprod (A ⊞ B) O ≪≫ biprod.mapIso (F.mapBiprod A B) (Iso.refl (F.obj O))

private theorem nativeNestedBiprodCoefficientIso_boundary (F : C ⥤ D) [F.Additive]
    (A B O : C) :
    (nativeNestedBiprodCoefficientIso F A B O).hom ≫ biprod.fst ≫ biprod.fst =
      F.map (biprod.fst ≫ biprod.fst : (A ⊞ B) ⊞ O ⟶ A) := by
  change ((F.mapBiprod (A ⊞ B) O).hom ≫
      biprod.map (F.mapBiprod A B).hom (𝟙 _)) ≫ biprod.fst ≫ biprod.fst = _
  rw [Category.assoc, biprod.map_fst_assoc, ← Category.assoc,
    Functor.mapBiprod_hom, biprod.lift_fst, Category.assoc,
    Functor.mapBiprod_hom, biprod.lift_fst,
    ← F.map_comp]

private theorem nativeNestedBiprodCoefficientIso_homology (F : C ⥤ D) [F.Additive]
    (A B O : C) :
    (nativeNestedBiprodCoefficientIso F A B O).hom ≫ biprod.fst ≫ biprod.snd =
      F.map (biprod.fst ≫ biprod.snd : (A ⊞ B) ⊞ O ⟶ B) := by
  change ((F.mapBiprod (A ⊞ B) O).hom ≫
      biprod.map (F.mapBiprod A B).hom (𝟙 _)) ≫ biprod.fst ≫ biprod.snd = _
  rw [Category.assoc, biprod.map_fst_assoc, ← Category.assoc,
    Functor.mapBiprod_hom, biprod.lift_fst, Category.assoc,
    Functor.mapBiprod_hom, biprod.lift_snd,
    ← F.map_comp]

private theorem nativeNestedBiprodCoefficientIso_outgoing (F : C ⥤ D) [F.Additive]
    (A B O : C) :
    (nativeNestedBiprodCoefficientIso F A B O).hom ≫ biprod.snd =
      F.map (biprod.snd : (A ⊞ B) ⊞ O ⟶ O) := by
  change ((F.mapBiprod (A ⊞ B) O).hom ≫
      biprod.map (F.mapBiprod A B).hom (𝟙 _)) ≫ biprod.snd = _
  rw [Category.assoc, biprod.map_snd, Category.comp_id,
    Functor.mapBiprod_hom, biprod.lift_snd]

/-- **The original finite degree decomposition has actual coefficient coordinates.**
For abelian \(C,D\), arbitrary \(K,s,i\), and additive \(F:C\to D\),
map the original native degree iso and the native finite-biproduct comparisons.
The earned kernel and cokernel comparisons give
\(F(K_i)\cong(\ker(F\pi_i)\oplus F(H_iK))\oplus\operatorname{coker}(F\iota_i)\).

Source: derived here. -/
def degreeKernelCokernelCoefficientIso (s : Splitting K) (F : C ⥤ D)
    [F.Additive] (i : I) :
    F.obj (K.X i) ≅ (kernel (F.map (K.homologyπ i)) ⊞ F.obj (K.homology i)) ⊞
      cokernel (F.map (K.iCycles i)) :=
  F.mapIso (s.degreeDecompositionIso i) ≪≫
    (nativeNestedBiprodCoefficientIso F (kernel (K.homologyπ i)) (K.homology i)
        (cokernel (K.iCycles i)) ≪≫
      biprod.mapIso
        (biprod.mapIso (s.homologyKernelCoefficientIso F i) (Iso.refl (F.obj (K.homology i))))
        (s.outgoingCokernelCoefficientIso F i))

/-- **The finite coefficient boundary coordinate retains the original projection.**
For actual \(K,s,F,i\), the boundary coordinate equals
\(u_{F,i}\circ F(r_i\circ r_i^Z)\), where \(r_i^Z\) is the native cycle
retraction and \(r_i\) the original boundary-kernel projection.

Source: derived here. -/
@[reassoc]
theorem degreeKernelCokernelCoefficientIso_boundary (s : Splitting K)
    (F : C ⥤ D) [F.Additive] (i : I) :
    (s.degreeKernelCokernelCoefficientIso F i).hom ≫ biprod.fst ≫ biprod.fst =
      F.map (s.cyclesRetraction i ≫ s.boundaryKernelProjection i) ≫
        (s.homologyKernelCoefficientIso F i).hom := by
  change (F.map (s.degreeDecompositionIso i).hom ≫
      ((nativeNestedBiprodCoefficientIso F _ _ _).hom ≫
        biprod.map (biprod.map (s.homologyKernelCoefficientIso F i).hom (𝟙 _))
          (s.outgoingCokernelCoefficientIso F i).hom)) ≫ biprod.fst ≫ biprod.fst = _
  rw [Category.assoc, Category.assoc, biprod.map_fst_assoc, Category.assoc,
    biprod.map_fst, ← Category.assoc, ← Category.assoc,
    nativeNestedBiprodCoefficientIso_boundary, ← F.map_comp,
    degreeDecompositionIso_hom_boundary]

/-- **The finite coefficient homology coordinate retains the original projection.**
For actual \(K,s,F,i\), its homology coordinate is
\(F(\pi_i\circ r_i^Z):F(K_i)\to F(H_iK)\), on the original native homology object.

Source: derived here. -/
@[reassoc]
theorem degreeKernelCokernelCoefficientIso_homology (s : Splitting K)
    (F : C ⥤ D) [F.Additive] (i : I) :
    (s.degreeKernelCokernelCoefficientIso F i).hom ≫ biprod.fst ≫ biprod.snd =
      F.map (s.cyclesRetraction i ≫ K.homologyπ i) := by
  change (F.map (s.degreeDecompositionIso i).hom ≫
      ((nativeNestedBiprodCoefficientIso F _ _ _).hom ≫
        biprod.map (biprod.map (s.homologyKernelCoefficientIso F i).hom (𝟙 _))
          (s.outgoingCokernelCoefficientIso F i).hom)) ≫ biprod.fst ≫ biprod.snd = _
  rw [Category.assoc, Category.assoc, biprod.map_fst_assoc, Category.assoc,
    biprod.map_snd, Category.comp_id, ← Category.assoc,
    nativeNestedBiprodCoefficientIso_homology, ← F.map_comp,
    degreeDecompositionIso_hom_homology]

/-- **The finite coefficient outgoing coordinate retains the original cokernel map.**
For actual \(K,s,F,i\), its outgoing coordinate is the native
\(q_{F\iota_i}:F(K_i)\to\operatorname{coker}(F\iota_i)\), obtained from
the original cokernel projection and the earned comparison.

Source: derived here. -/
@[reassoc]
theorem degreeKernelCokernelCoefficientIso_outgoing (s : Splitting K)
    (F : C ⥤ D) [F.Additive] (i : I) :
    (s.degreeKernelCokernelCoefficientIso F i).hom ≫ biprod.snd =
      cokernel.π (F.map (K.iCycles i)) := by
  change (F.map (s.degreeDecompositionIso i).hom ≫
      ((nativeNestedBiprodCoefficientIso F _ _ _).hom ≫
        biprod.map (biprod.map (s.homologyKernelCoefficientIso F i).hom (𝟙 _))
          (s.outgoingCokernelCoefficientIso F i).hom)) ≫ biprod.snd = _
  rw [Category.assoc, Category.assoc, biprod.map_snd, ← Category.assoc,
    nativeNestedBiprodCoefficientIso_outgoing, ← F.map_comp,
    degreeDecompositionIso_hom_outgoing, outgoingCokernelCoefficientIso_projection]

end HomologicalComplex.Splitting
