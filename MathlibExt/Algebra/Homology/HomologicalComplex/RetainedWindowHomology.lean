/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalNativeHomology
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalLocalComparisons
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalDualComparisons
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Coefficients on homology retained by two smart cuts

Let C and D be abelian categories, F : C ⥤ D additive, and K an integer cochain
complex. At a degree a ≤ n ≤ b, the native smart-cut homology maps identify the
homology of A K = (K.truncGE a).truncLE b and B K = (K.truncLE b).truncGE a
with Hⁿ K. The coefficient comparisons use the actual kernel and cokernel
diagrams at the two cut endpoints.

The characteristic equations first compare actual mapped projections and
inclusions. The final squares additionally retain the native
PreservesLeftHomologyOf conditions for K, its intermediate cut, and its window.
Thus every occurrence of Hⁿ(F L) ≅ F(Hⁿ L) is the native comparison for that L.

Source: the native short-complex homology naturality square, composed with the
smart-cut projection and inclusion characteristic equations.
-/

public section

universe uC vC uD vD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

private lemma nativeMappedHomology_naturality (F : C ⥤ D) [F.Additive]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ)
    [F.PreservesLeftHomologyOf (K.sc n)] [F.PreservesLeftHomologyOf (L.sc n)] :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ) n ≫
        ((L.sc n).mapHomologyIso F).hom =
      ((K.sc n).mapHomologyIso F).hom ≫ F.map (homologyMap φ n) := by
  simpa only [] using
    (ShortComplex.mapHomologyIso_hom_naturality (F := F)
      (φ := (shortComplexFunctor C (.up ℤ) n).map φ))

/-- **The right cospan leg retains the mapped lower projection.**

For abelian C : Type uC and D : Type uD, with morphism universes vC and vD,
let F : C ⥤ D be additive, K an integer cochain complex, and a ≤ n ≤ b.
Write E for the native retained-degree isomorphism
Hⁿ((F K).truncGE a |≤b) ≅ Hⁿ(F K), and R for the actual right cospan leg.
Then
\[
 E\,H^n(F\pi_a)=H^n(R)\,H^n(\iota_b).
\]
No kernel, cokernel, or homology preservation hypothesis is needed here.

Source: lower coefficient projection and upper truncation naturality. -/
lemma retainedSmartInterval_rightLeg_homology (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b) :
    (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
        a b n han hnb).hom ≫
        homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (K.πTruncGE a)) n =
      homologyMap (smartIntervalRightLeg K F a b) n ≫
        homologyMap (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncGE a)).ιTruncLE b)
          n := by
  have hπ :
      homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (K.πTruncGE a)) n =
        homologyMap (((F.mapHomologicalComplex (.up ℤ)).obj K).πTruncGE a) n ≫
          homologyMap (lowerSmartCoefficientMorphism K F a) n := by
    rw [← homologyMap_comp, π_comp_lowerSmartCoefficientMorphism]
  calc
    _ = ((smartIntervalNativeHomologyIso
          ((F.mapHomologicalComplex (.up ℤ)).obj K) a b n han hnb).hom ≫
          homologyMap (((F.mapHomologicalComplex (.up ℤ)).obj K).πTruncGE a) n) ≫
        homologyMap (lowerSmartCoefficientMorphism K F a) n := by
          rw [hπ, Category.assoc]
    _ = homologyMap
          ((((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE a).ιTruncLE b) n ≫
        homologyMap (lowerSmartCoefficientMorphism K F a) n := by
          rw [smartIntervalNativeHomologyIso_comp_π]
    _ = _ := by
      change homologyMap
          ((((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE a).ιTruncLE b) n ≫
          homologyMap (lowerSmartCoefficientMorphism K F a) n =
        homologyMap (truncLEMap (lowerSmartCoefficientMorphism K F a) b) n ≫
          homologyMap
            (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncGE a)).ιTruncLE b) n
      rw [← homologyMap_comp, ← homologyMap_comp, ιTruncLE_naturality]

/-- **The interval coefficient isomorphism retains both native cut arrows.**

Let C : Type uC and D : Type uD be abelian with morphism universes vC and vD.
For additive F : C ⥤ D, K : CochainComplex C ℤ, and a ≤ n ≤ b, assume F
preserves the kernel diagram of (K.truncGE a).sc b and the cokernel diagram
of K.sc a. If W : F(A K) ≅ A(F K) and E : Hⁿ(A(F K)) ≅ Hⁿ(F K), then
\[
 H^n(W)\,E\,H^n(F\pi_a)=H^n(F\iota_b).
\]
Here the inclusion on the right has source A K and target K.truncGE a.

Source: the actual coefficient cospan and its right-leg characteristic. -/
lemma retainedSmartIntervalCoefficientIso_comp_mappedProjection
    (K : CochainComplex C ℤ) (F : C ⥤ D) [F.Additive]
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F]
    [PreservesColimit (parallelPair (K.sc a).f 0) F] :
    homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
        (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom ≫
        homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (K.πTruncGE a)) n =
      homologyMap
        ((F.mapHomologicalComplex (.up ℤ)).map ((K.truncGE a).ιTruncLE b)) n := by
  have hW :
      homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
        homologyMap (smartIntervalRightLeg K F a b) n =
      homologyMap (smartIntervalLeftLeg K F a b) n := by
    rw [← homologyMap_comp, smartIntervalCoefficientIso_hom_comp_right]
  calc
    _ = homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
        (homologyMap (smartIntervalRightLeg K F a b) n ≫
          homologyMap
            (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncGE a)).ιTruncLE b) n) := by
      rw [retainedSmartInterval_rightLeg_homology]
    _ = homologyMap (smartIntervalLeftLeg K F a b) n ≫
        homologyMap
          (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncGE a)).ιTruncLE b) n := by
      rw [← Category.assoc, hW]
    _ = _ := by
      change homologyMap (upperSmartCoefficientMorphism (K.truncGE a) F b) n ≫
          homologyMap
            (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncGE a)).ιTruncLE b) n = _
      rw [← homologyMap_comp, upperSmartCoefficientMorphism_comp_ι]

/-- **The dual span leg retains the mapped upper inclusion.**

For abelian C : Type uC and D : Type uD, with morphism universes vC and vD,
take additive F : C ⥤ D, K an integer cochain complex, and a ≤ n ≤ b.
Let R be the actual right span leg and E : Hⁿ(B(F K)) ≅ Hⁿ(F K) the native
retained-degree isomorphism. The original lower projection on F(K.truncLE b)
satisfies
\[
 H^n(\pi_a)\,H^n(R)\,E=H^n(F\iota_b).
\]
The statement retains arbitrary additive F.

Source: lower truncation naturality and the upper coefficient inclusion. -/
lemma retainedSmartDualInterval_rightLeg_homology (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b) :
    homologyMap
        (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncLE b)).πTruncGE a) n ≫
        homologyMap (smartDualIntervalRightLeg K F a b) n ≫
        (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom =
      homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (K.ιTruncLE b)) n := by
  have hπ :
      homologyMap
          (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncLE b)).πTruncGE a) n ≫
        homologyMap (smartDualIntervalRightLeg K F a b) n =
      homologyMap (upperSmartCoefficientMorphism K F b) n ≫
        homologyMap
          ((((F.mapHomologicalComplex (.up ℤ)).obj K).truncLE b).πTruncGE a) n := by
    change homologyMap
          (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncLE b)).πTruncGE a) n ≫
        homologyMap (truncGEMap (upperSmartCoefficientMorphism K F b) a) n = _
    rw [← homologyMap_comp, πTruncGE_naturality, homologyMap_comp]
  calc
    _ = homologyMap (upperSmartCoefficientMorphism K F b) n ≫
        (homologyMap
            ((((F.mapHomologicalComplex (.up ℤ)).obj K).truncLE b).πTruncGE a) n ≫
          (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
            a b n han hnb).hom) := by
      rw [← Category.assoc, hπ, Category.assoc]
    _ = homologyMap (upperSmartCoefficientMorphism K F b) n ≫
        homologyMap (((F.mapHomologicalComplex (.up ℤ)).obj K).ιTruncLE b) n := by
      rw [π_comp_smartCoIntervalNativeHomologyIso]
    _ = _ := by
      rw [← homologyMap_comp, upperSmartCoefficientMorphism_comp_ι]

/-- **The cointerval coefficient isomorphism retains the two native cut arrows.**

Let C : Type uC and D : Type uD be abelian with morphism universes vC and vD.
For additive F : C ⥤ D, K : CochainComplex C ℤ, and a ≤ n ≤ b, assume F
preserves the cokernel diagram of (K.truncLE b).sc a and the kernel diagram
of K.sc b. Writing W : F(B K) ≅ B(F K) and E : Hⁿ(B(F K)) ≅ Hⁿ(F K),
\[
 H^n(F\pi_a)\,H^n(W)\,E=H^n(F\iota_b).
\]
The projection has source K.truncLE b and target B K.

Source: the actual coefficient span and its right-leg characteristic. -/
lemma retainedSmartDualIntervalCoefficientIso_mappedProjection_comp
    (K : CochainComplex C ℤ) (F : C ⥤ D) [F.Additive]
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b)
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) F]
    [PreservesLimit (parallelPair (K.sc b).g 0) F] :
    homologyMap
        ((F.mapHomologicalComplex (.up ℤ)).map ((K.truncLE b).πTruncGE a)) n ≫
        homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
        (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom =
      homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (K.ιTruncLE b)) n := by
  have hπ :
      homologyMap
          ((F.mapHomologicalComplex (.up ℤ)).map ((K.truncLE b).πTruncGE a)) n =
      homologyMap
          (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncLE b)).πTruncGE a) n ≫
        homologyMap (smartDualIntervalLeftLeg K F a b) n := by
    change _ = homologyMap
          (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncLE b)).πTruncGE a) n ≫
        homologyMap (lowerSmartCoefficientMorphism (K.truncLE b) F a) n
    rw [← homologyMap_comp, π_comp_lowerSmartCoefficientMorphism]
  have hW :
      homologyMap (smartDualIntervalLeftLeg K F a b) n ≫
        homologyMap (smartDualIntervalCoefficientIso K F a b).hom n =
      homologyMap (smartDualIntervalRightLeg K F a b) n := by
    rw [← homologyMap_comp, smartDualIntervalCoefficientIso_left_comp_hom]
  calc
    _ = homologyMap
          (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncLE b)).πTruncGE a) n ≫
        homologyMap (smartDualIntervalRightLeg K F a b) n ≫
        (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom := by
      rw [hπ]
      simpa only [Category.assoc] using congrArg
        (fun t => homologyMap
          (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncLE b)).πTruncGE a) n ≫
          t ≫ (smartCoIntervalNativeHomologyIso
            ((F.mapHomologicalComplex (.up ℤ)).obj K) a b n han hnb).hom) hW
    _ = _ := retainedSmartDualInterval_rightLeg_homology K F a b n han hnb

/-- **The retained interval square uses the native homology comparison.**

Let C : Type uC and D : Type uD be abelian with morphism universes vC and vD,
F : C ⥤ D additive, K : CochainComplex C ℤ, and a ≤ n ≤ b. Assume the
two interval kernel/cokernel diagrams are preserved, and the native
PreservesLeftHomologyOf conditions hold for K.sc n, (K.truncGE a).sc n, and
((K.truncGE a).truncLE b).sc n. Write c_L : Hⁿ(F L) ≅ F(Hⁿ L) for those
native comparisons, W for the interval coefficient isomorphism, and E_L for
the retained-degree homology isomorphism. Then
\[
 H^n(W)\,E_{F K}\,c_K=c_{A K}\,F(E_K).
\]

Source: native homology naturality for the original cut inclusion and projection. -/
lemma retainedSmartIntervalCoefficient_homology
    (K : CochainComplex C ℤ) (F : C ⥤ D) [F.Additive]
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F]
    [PreservesColimit (parallelPair (K.sc a).f 0) F]
    [F.PreservesLeftHomologyOf (K.sc n)]
    [F.PreservesLeftHomologyOf ((K.truncGE a).sc n)]
    [F.PreservesLeftHomologyOf (((K.truncGE a).truncLE b).sc n)] :
    homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
        (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom ≫ ((K.sc n).mapHomologyIso F).hom =
      ((((K.truncGE a).truncLE b).sc n).mapHomologyIso F).hom ≫
        F.map (smartIntervalNativeHomologyIso K a b n han hnb).hom := by
  letI : QuasiIsoAt (K.πTruncGE a) n := quasiIsoAt_πTruncGE K a n han
  apply (cancel_mono (F.map (homologyMap (K.πTruncGE a) n))).1
  calc
    _ = (homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
          (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
            a b n han hnb).hom ≫
          homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (K.πTruncGE a)) n) ≫
        (((K.truncGE a).sc n).mapHomologyIso F).hom := by
      simpa only [Category.assoc] using congrArg
        (fun t => homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
          (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
            a b n han hnb).hom ≫ t)
        (nativeMappedHomology_naturality F (K.πTruncGE a) n).symm
    _ = homologyMap
          ((F.mapHomologicalComplex (.up ℤ)).map ((K.truncGE a).ιTruncLE b)) n ≫
        (((K.truncGE a).sc n).mapHomologyIso F).hom := by
      rw [retainedSmartIntervalCoefficientIso_comp_mappedProjection]
    _ = ((((K.truncGE a).truncLE b).sc n).mapHomologyIso F).hom ≫
        F.map (homologyMap ((K.truncGE a).ιTruncLE b) n) :=
      nativeMappedHomology_naturality F ((K.truncGE a).ιTruncLE b) n
    _ = _ := by
      rw [Category.assoc, ← F.map_comp, smartIntervalNativeHomologyIso_comp_π]

/-- **The retained cointerval square uses the native homology comparison.**

For abelian C : Type uC and D : Type uD, with morphism universes vC and vD,
take additive F : C ⥤ D, K : CochainComplex C ℤ, and a ≤ n ≤ b. Preserve
the cointerval cokernel and kernel diagrams and the native left homology
of K.sc n, (K.truncLE b).sc n, and ((K.truncLE b).truncGE a).sc n.
With W : F(B K) ≅ B(F K), native c_L, and retained-degree isomorphisms E_L,
\[
 H^n(W)\,E_{F K}\,c_K=c_{B K}\,F(E_K).
\]
Every comparison belongs to the specified short complex.

Source: native homology naturality and the actual coefficient span. -/
lemma retainedSmartDualIntervalCoefficient_homology
    (K : CochainComplex C ℤ) (F : C ⥤ D) [F.Additive]
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b)
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) F]
    [PreservesLimit (parallelPair (K.sc b).g 0) F]
    [F.PreservesLeftHomologyOf (K.sc n)]
    [F.PreservesLeftHomologyOf ((K.truncLE b).sc n)]
    [F.PreservesLeftHomologyOf (((K.truncLE b).truncGE a).sc n)] :
    homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
        (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom ≫ ((K.sc n).mapHomologyIso F).hom =
      ((((K.truncLE b).truncGE a).sc n).mapHomologyIso F).hom ≫
        F.map (smartCoIntervalNativeHomologyIso K a b n han hnb).hom := by
  letI : QuasiIsoAt
      (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncLE b)).πTruncGE a) n :=
    quasiIsoAt_πTruncGE _ a n han
  letI : IsIso (smartDualIntervalLeftLeg K F a b) :=
    smartDualIntervalLeftLeg_isIso K F a b
  have hπ :
      homologyMap
          ((F.mapHomologicalComplex (.up ℤ)).map ((K.truncLE b).πTruncGE a)) n =
      homologyMap
          (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncLE b)).πTruncGE a) n ≫
        homologyMap (smartDualIntervalLeftLeg K F a b) n := by
    change _ = homologyMap
          (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncLE b)).πTruncGE a) n ≫
        homologyMap (lowerSmartCoefficientMorphism (K.truncLE b) F a) n
    rw [← homologyMap_comp, π_comp_lowerSmartCoefficientMorphism]
  letI : IsIso (homologyMap
      ((F.mapHomologicalComplex (.up ℤ)).map ((K.truncLE b).πTruncGE a)) n) := by
    rw [hπ]
    infer_instance
  apply (cancel_epi (homologyMap
    ((F.mapHomologicalComplex (.up ℤ)).map ((K.truncLE b).πTruncGE a)) n)).1
  calc
    _ = homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (K.ιTruncLE b)) n ≫
        ((K.sc n).mapHomologyIso F).hom := by
      simpa only [Category.assoc] using congrArg
        (fun t => t ≫ ((K.sc n).mapHomologyIso F).hom)
        (retainedSmartDualIntervalCoefficientIso_mappedProjection_comp
          K F a b n han hnb)
    _ = (((K.truncLE b).sc n).mapHomologyIso F).hom ≫
        F.map (homologyMap (K.ιTruncLE b) n) :=
      nativeMappedHomology_naturality F (K.ιTruncLE b) n
    _ = ((((K.truncLE b).sc n).mapHomologyIso F).hom ≫
          F.map (homologyMap ((K.truncLE b).πTruncGE a) n)) ≫
        F.map (smartCoIntervalNativeHomologyIso K a b n han hnb).hom := by
      rw [Category.assoc, ← F.map_comp, π_comp_smartCoIntervalNativeHomologyIso]
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun t => t ≫ F.map (smartCoIntervalNativeHomologyIso K a b n han hnb).hom)
        (nativeMappedHomology_naturality F ((K.truncLE b).πTruncGE a) n).symm

end CochainComplex
