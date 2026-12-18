/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.RetainedWindowHomology
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationCoefficientInterchange

/-!
# Independence of the retained-window coefficient route

For an additive functor F between abelian categories, the four actual cut
diagrams give coefficient isomorphisms for both smart-window orders. The first
equation compares their native retained-degree homology maps without assuming
that F preserves homology.

When the displayed native short-complex homology comparisons exist, the inverse
window routes both recover the native comparison on the original complex.
These are equations among existing maps, rather than new comparison factories.

Source: the actual four-diagram coefficient square and native cut homology.
-/

public section

universe uC vC uD vD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The four local cut diagrams make the retained homology routes agree.**

Let C : Type uC and D : Type uD be abelian with morphism universes vC and vD,
F : C ⥤ D additive, K : CochainComplex C ℤ, and a ≤ n ≤ b. Preserve the
kernel diagrams of (K.truncGE a).sc b and K.sc b, and the cokernel diagrams
of K.sc a and (K.truncLE b).sc a. For the actual interchange z : B K → A K,
coefficient isomorphisms W_A,W_B, and native retained-degree maps E_A,E_B,
\[
 H^n(Fz)\,H^n(W_A)\,E_{A,F K}=H^n(W_B)\,E_{B,F K}.
\]
This equation has target Hⁿ(F K) and assumes no homology preservation.

Source: the four-diagram coefficient square and native interchange homology. -/
lemma retainedSmartIntervalCoefficient_interchange_homology
    (K : CochainComplex C ℤ) (F : C ⥤ D) [F.Additive]
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F]
    [PreservesColimit (parallelPair (K.sc a).f 0) F]
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) F]
    [PreservesLimit (parallelPair (K.sc b).g 0) F] :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map
        (smartTruncationInterchange K a b)) n ≫
        homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
        (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom =
      homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
        (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom := by
  have hW :
      homologyMap ((F.mapHomologicalComplex (.up ℤ)).map
          (smartTruncationInterchange K a b)) n ≫
        homologyMap (smartIntervalCoefficientIso K F a b).hom n =
      homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
        homologyMap
          (smartTruncationInterchange ((F.mapHomologicalComplex (.up ℤ)).obj K) a b) n := by
    rw [← homologyMap_comp, smartTruncationCoefficientInterchange_local_square,
      homologyMap_comp]
  calc
    _ = homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
        homologyMap
          (smartTruncationInterchange ((F.mapHomologicalComplex (.up ℤ)).obj K) a b) n ≫
        (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom := by
      simpa only [Category.assoc] using congrArg
        (fun t => t ≫ (smartIntervalNativeHomologyIso
          ((F.mapHomologicalComplex (.up ℤ)).obj K) a b n han hnb).hom) hW
    _ = _ := by
      rw [smartTruncationInterchange_homology_characteristic]

/-- **The inverse interval route recovers the original native comparison.**

For abelian C : Type uC and D : Type uD, with morphism universes vC and vD,
take additive F : C ⥤ D, K : CochainComplex C ℤ, and a ≤ n ≤ b.
Preserve the two interval cut diagrams and native left homology of K,
K.truncGE a, and A K at n. For W : F(A K) ≅ A(F K), retained-degree E,
and the native c_L comparisons,
\[
 E_{F K}^{-1}\,H^n(W^{-1})\,c_{A K}\,F(E_K)=c_K.
\]
The inverse maps are those of the actual window and native homology isomorphisms.

Source: the retained interval coefficient characteristic equation. -/
lemma retainedSmartIntervalCoefficient_inverse_homology
    (K : CochainComplex C ℤ) (F : C ⥤ D) [F.Additive]
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F]
    [PreservesColimit (parallelPair (K.sc a).f 0) F]
    [F.PreservesLeftHomologyOf (K.sc n)]
    [F.PreservesLeftHomologyOf ((K.truncGE a).sc n)]
    [F.PreservesLeftHomologyOf (((K.truncGE a).truncLE b).sc n)] :
    (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
        a b n han hnb).inv ≫
        homologyMap (smartIntervalCoefficientIso K F a b).inv n ≫
        ((((K.truncGE a).truncLE b).sc n).mapHomologyIso F).hom ≫
        F.map (smartIntervalNativeHomologyIso K a b n han hnb).hom =
      ((K.sc n).mapHomologyIso F).hom := by
  let w := (homologyFunctor D (.up ℤ) n).mapIso (smartIntervalCoefficientIso K F a b)
  let e := smartIntervalNativeHomologyIso
    ((F.mapHomologicalComplex (.up ℤ)).obj K) a b n han hnb
  change e.inv ≫ w.inv ≫
      ((((K.truncGE a).truncLE b).sc n).mapHomologyIso F).hom ≫
      F.map (smartIntervalNativeHomologyIso K a b n han hnb).hom =
    ((K.sc n).mapHomologyIso F).hom
  have h : w.hom ≫ e.hom ≫ ((K.sc n).mapHomologyIso F).hom =
      ((((K.truncGE a).truncLE b).sc n).mapHomologyIso F).hom ≫
        F.map (smartIntervalNativeHomologyIso K a b n han hnb).hom :=
    retainedSmartIntervalCoefficient_homology K F a b n han hnb
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    (congrArg (fun t => e.inv ≫ w.inv ≫ t) h).symm

/-- **The inverse cointerval route recovers the original native comparison.**

Let C : Type uC and D : Type uD be abelian with morphism universes vC and vD,
F : C ⥤ D additive, K : CochainComplex C ℤ, and a ≤ n ≤ b.
Preserve the two cointerval cut diagrams and native left homology of K,
K.truncLE b, and B K at n. For W : F(B K) ≅ B(F K), retained-degree E,
and native comparisons c_L,
\[
 E_{F K}^{-1}\,H^n(W^{-1})\,c_{B K}\,F(E_K)=c_K.
\]
The statement retains the specified native left homology conditions.

Source: the retained cointerval coefficient characteristic equation. -/
lemma retainedSmartDualIntervalCoefficient_inverse_homology
    (K : CochainComplex C ℤ) (F : C ⥤ D) [F.Additive]
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b)
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) F]
    [PreservesLimit (parallelPair (K.sc b).g 0) F]
    [F.PreservesLeftHomologyOf (K.sc n)]
    [F.PreservesLeftHomologyOf ((K.truncLE b).sc n)]
    [F.PreservesLeftHomologyOf (((K.truncLE b).truncGE a).sc n)] :
    (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
        a b n han hnb).inv ≫
        homologyMap (smartDualIntervalCoefficientIso K F a b).inv n ≫
        ((((K.truncLE b).truncGE a).sc n).mapHomologyIso F).hom ≫
        F.map (smartCoIntervalNativeHomologyIso K a b n han hnb).hom =
      ((K.sc n).mapHomologyIso F).hom := by
  let w := (homologyFunctor D (.up ℤ) n).mapIso
    (smartDualIntervalCoefficientIso K F a b)
  let e := smartCoIntervalNativeHomologyIso
    ((F.mapHomologicalComplex (.up ℤ)).obj K) a b n han hnb
  change e.inv ≫ w.inv ≫
      ((((K.truncLE b).truncGE a).sc n).mapHomologyIso F).hom ≫
      F.map (smartCoIntervalNativeHomologyIso K a b n han hnb).hom =
    ((K.sc n).mapHomologyIso F).hom
  have h : w.hom ≫ e.hom ≫ ((K.sc n).mapHomologyIso F).hom =
      ((((K.truncLE b).truncGE a).sc n).mapHomologyIso F).hom ≫
        F.map (smartCoIntervalNativeHomologyIso K a b n han hnb).hom :=
    retainedSmartDualIntervalCoefficient_homology K F a b n han hnb
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    (congrArg (fun t => e.inv ≫ w.inv ≫ t) h).symm

/-- **Both inverse cut orders recover the same native coefficient map.**

For abelian C : Type uC and D : Type uD, with morphism universes vC and vD,
take additive F : C ⥤ D and K : CochainComplex C ℤ with a ≤ n ≤ b.
Preserve all four actual cut diagrams and native left homology at n for
K, K.truncGE a, A K, K.truncLE b, and B K. The two existing inverse routes satisfy
\[
 E_{A,F K}^{-1}H^n(W_A^{-1})c_{A K}F(E_{A,K})
 =E_{B,F K}^{-1}H^n(W_B^{-1})c_{B K}F(E_{B,K}).
\]
Both sides have source Hⁿ(F K) and target F(Hⁿ K).

Source: the two inverse characteristic equations. -/
lemma retainedSmartIntervalCoefficient_inverse_route_independent
    (K : CochainComplex C ℤ) (F : C ⥤ D) [F.Additive]
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F]
    [PreservesColimit (parallelPair (K.sc a).f 0) F]
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) F]
    [PreservesLimit (parallelPair (K.sc b).g 0) F]
    [F.PreservesLeftHomologyOf (K.sc n)]
    [F.PreservesLeftHomologyOf ((K.truncGE a).sc n)]
    [F.PreservesLeftHomologyOf (((K.truncGE a).truncLE b).sc n)]
    [F.PreservesLeftHomologyOf ((K.truncLE b).sc n)]
    [F.PreservesLeftHomologyOf (((K.truncLE b).truncGE a).sc n)] :
    (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
        a b n han hnb).inv ≫
        homologyMap (smartIntervalCoefficientIso K F a b).inv n ≫
        ((((K.truncGE a).truncLE b).sc n).mapHomologyIso F).hom ≫
        F.map (smartIntervalNativeHomologyIso K a b n han hnb).hom =
      (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).inv ≫
        homologyMap (smartDualIntervalCoefficientIso K F a b).inv n ≫
        ((((K.truncLE b).truncGE a).sc n).mapHomologyIso F).hom ≫
        F.map (smartCoIntervalNativeHomologyIso K a b n han hnb).hom :=
  (retainedSmartIntervalCoefficient_inverse_homology K F a b n han hnb).trans
    (retainedSmartDualIntervalCoefficient_inverse_homology K F a b n han hnb).symm

end CochainComplex
