/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.RetainedWindowHomology
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalNativeHomologyNaturality
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartDualIntervalNaturality

/-!
# Naturality of native retained-window coefficient squares

The source and coefficient diagrams below compare the actual composite
Hⁿ(F(A K)) → Hⁿ(A(F K)) → Hⁿ(F K) → F(Hⁿ K), and its cointerval analogue.
They use native homology comparisons at the uncut complexes only.

The source statements retain local left homology preservation. The coefficient
statements additionally retain the right homology conditions used by the native
short-complex mapNatTrans equation. Neither statement asks a coefficient map to
be invertible or a coefficient functor to be full.

Source: smart-window source/coefficient naturality and native homology maps.
-/

public section

universe uC vC uD vD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

private lemma nativeRetainedSource_square (F : C ⥤ D) [F.Additive]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ)
    [F.PreservesLeftHomologyOf (K.sc n)] [F.PreservesLeftHomologyOf (L.sc n)] :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ) n ≫
        ((L.sc n).mapHomologyIso F).hom =
      ((K.sc n).mapHomologyIso F).hom ≫ F.map (homologyMap φ n) := by
  simpa only [] using
    (ShortComplex.mapHomologyIso_hom_naturality (F := F)
      (φ := (shortComplexFunctor C (.up ℤ) n).map φ))

private lemma nativeRetainedCoefficient_square
    (K : CochainComplex C ℤ) {F G : C ⥤ D} [F.Additive] [G.Additive]
    (τ : F ⟶ G) (n : ℤ)
    [F.PreservesLeftHomologyOf (K.sc n)] [G.PreservesLeftHomologyOf (K.sc n)]
    [F.PreservesRightHomologyOf (K.sc n)] [G.PreservesRightHomologyOf (K.sc n)] :
    homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app K) n ≫
        ((K.sc n).mapHomologyIso G).hom =
      ((K.sc n).mapHomologyIso F).hom ≫ τ.app (K.homology n) := by
  have h := congrArg (fun t => t ≫ ((K.sc n).mapHomologyIso G).hom)
    (ShortComplex.homologyMap_mapNatTrans (K.sc n) τ)
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h

/-- **A complex map intertwines the native interval coefficient paths.**

Let C : Type uC and D : Type uD be abelian with morphism universes vC and vD.
For additive F : C ⥤ D, a map φ : K ⟶ L of integer cochain complexes,
and a ≤ n ≤ b, preserve the two interval cut diagrams of each K and L
and native left homology of K.sc n and L.sc n. Set
N_K = Hⁿ(W_K) E_{F K} c_K, using the actual coefficient isomorphism W_K,
retained-degree isomorphism E, and native comparison c. Then
\[
 H^n(F(A\varphi))\,N_L=N_K\,F(H^n\varphi).
\]
No preservation hypothesis on homology of the cut complexes is added.

Source: native homology naturality and interval source naturality. -/
lemma retainedSmartInterval_homology_source
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (F : C ⥤ D) [F.Additive]
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F]
    [PreservesColimit (parallelPair (K.sc a).f 0) F]
    [PreservesLimit (parallelPair ((L.truncGE a).sc b).g 0) F]
    [PreservesColimit (parallelPair (L.sc a).f 0) F]
    [F.PreservesLeftHomologyOf (K.sc n)] [F.PreservesLeftHomologyOf (L.sc n)] :
    homologyMap
        ((F.mapHomologicalComplex (.up ℤ)).map (truncLEMap (truncGEMap φ a) b)) n ≫
        homologyMap (smartIntervalCoefficientIso L F a b).hom n ≫
        (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj L)
          a b n han hnb).hom ≫ ((L.sc n).mapHomologyIso F).hom =
      homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
        (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom ≫ ((K.sc n).mapHomologyIso F).hom ≫
        F.map (homologyMap φ n) := by
  have hW :
      homologyMap
          ((F.mapHomologicalComplex (.up ℤ)).map (truncLEMap (truncGEMap φ a) b)) n ≫
        homologyMap (smartIntervalCoefficientIso L F a b).hom n =
      homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
        homologyMap
          (truncLEMap (truncGEMap ((F.mapHomologicalComplex (.up ℤ)).map φ) a) b) n := by
    rw [← homologyMap_comp, smartIntervalCoefficientIso_naturality, homologyMap_comp]
  calc
    _ = homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
        homologyMap
          (truncLEMap (truncGEMap ((F.mapHomologicalComplex (.up ℤ)).map φ) a) b) n ≫
        (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj L)
          a b n han hnb).hom ≫ ((L.sc n).mapHomologyIso F).hom := by
      simpa only [Category.assoc] using congrArg
        (fun t => t ≫ (smartIntervalNativeHomologyIso
          ((F.mapHomologicalComplex (.up ℤ)).obj L) a b n han hnb).hom ≫
          ((L.sc n).mapHomologyIso F).hom) hW
    _ = homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
        (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom ≫
        homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ) n ≫
        ((L.sc n).mapHomologyIso F).hom := by
      simpa only [Category.assoc] using congrArg
        (fun t => homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
          t ≫ ((L.sc n).mapHomologyIso F).hom)
        (smartIntervalNativeHomologyIso_naturality
          ((F.mapHomologicalComplex (.up ℤ)).map φ) a b n han hnb)
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun t => homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
          (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
            a b n han hnb).hom ≫ t)
        (nativeRetainedSource_square F φ n)

/-- **A complex map intertwines the native cointerval coefficient paths.**

For abelian C : Type uC and D : Type uD, with morphism universes vC and vD,
let F : C ⥤ D be additive, φ : K ⟶ L an integer cochain map, and a ≤ n ≤ b.
Preserve the two cointerval cut diagrams of each complex and native left
homology of K.sc n and L.sc n. For the actual cointerval path
N_K = Hⁿ(W_K) E_{F K} c_K,
\[
 H^n(F(B\varphi))\,N_L=N_K\,F(H^n\varphi).
\]
The maps φ and F(φ) need no invertibility assumption.

Source: cointerval source naturality and native homology naturality. -/
lemma retainedSmartDualInterval_homology_source
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (F : C ⥤ D) [F.Additive]
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b)
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) F]
    [PreservesLimit (parallelPair (K.sc b).g 0) F]
    [PreservesColimit (parallelPair ((L.truncLE b).sc a).f 0) F]
    [PreservesLimit (parallelPair (L.sc b).g 0) F]
    [F.PreservesLeftHomologyOf (K.sc n)] [F.PreservesLeftHomologyOf (L.sc n)] :
    homologyMap
        ((F.mapHomologicalComplex (.up ℤ)).map (truncGEMap (truncLEMap φ b) a)) n ≫
        homologyMap (smartDualIntervalCoefficientIso L F a b).hom n ≫
        (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj L)
          a b n han hnb).hom ≫ ((L.sc n).mapHomologyIso F).hom =
      homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
        (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom ≫ ((K.sc n).mapHomologyIso F).hom ≫
        F.map (homologyMap φ n) := by
  have hW :
      homologyMap
          ((F.mapHomologicalComplex (.up ℤ)).map (truncGEMap (truncLEMap φ b) a)) n ≫
        homologyMap (smartDualIntervalCoefficientIso L F a b).hom n =
      homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
        homologyMap
          (truncGEMap (truncLEMap ((F.mapHomologicalComplex (.up ℤ)).map φ) b) a) n := by
    rw [← homologyMap_comp, smartDualIntervalCoefficientIso_naturality, homologyMap_comp]
  calc
    _ = homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
        homologyMap
          (truncGEMap (truncLEMap ((F.mapHomologicalComplex (.up ℤ)).map φ) b) a) n ≫
        (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj L)
          a b n han hnb).hom ≫ ((L.sc n).mapHomologyIso F).hom := by
      simpa only [Category.assoc] using congrArg
        (fun t => t ≫ (smartCoIntervalNativeHomologyIso
          ((F.mapHomologicalComplex (.up ℤ)).obj L) a b n han hnb).hom ≫
          ((L.sc n).mapHomologyIso F).hom) hW
    _ = homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
        (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom ≫
        homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ) n ≫
        ((L.sc n).mapHomologyIso F).hom := by
      simpa only [Category.assoc] using congrArg
        (fun t => homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
          t ≫ ((L.sc n).mapHomologyIso F).hom)
        (smartCoIntervalNativeHomologyIso_naturality
          ((F.mapHomologicalComplex (.up ℤ)).map φ) a b n han hnb)
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun t => homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
          (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
            a b n han hnb).hom ≫ t)
        (nativeRetainedSource_square F φ n)

/-- **A noninvertible coefficient map intertwines interval homology paths.**

Let C : Type uC and D : Type uD be abelian with morphism universes vC and vD,
F,G : C ⥤ D additive, τ : F ⟶ G arbitrary, and a ≤ n ≤ b for
K : CochainComplex C ℤ. Preserve both interval diagrams for each functor and
both native left and right homology of K.sc n. With native interval paths
N_F = Hⁿ(W_F) E_{F K} c_F and N_G defined likewise,
\[
 H^n(\tau_{A K})\,N_G=N_F\,\tau_{H^nK}.
\]
The right homology conditions are the local context of the native mapNatTrans
formula; no exactness or fullness of either functor is asserted.

Source: the actual coefficient square and native mapNatTrans. -/
lemma retainedSmartInterval_homology_coefficient
    (K : CochainComplex C ℤ) {F G : C ⥤ D} [F.Additive] [G.Additive]
    (τ : F ⟶ G) (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F]
    [PreservesColimit (parallelPair (K.sc a).f 0) F]
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) G]
    [PreservesColimit (parallelPair (K.sc a).f 0) G]
    [F.PreservesLeftHomologyOf (K.sc n)] [G.PreservesLeftHomologyOf (K.sc n)]
    [F.PreservesRightHomologyOf (K.sc n)] [G.PreservesRightHomologyOf (K.sc n)] :
    homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app ((K.truncGE a).truncLE b)) n ≫
        homologyMap (smartIntervalCoefficientIso K G a b).hom n ≫
        (smartIntervalNativeHomologyIso ((G.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom ≫ ((K.sc n).mapHomologyIso G).hom =
      homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
        (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom ≫ ((K.sc n).mapHomologyIso F).hom ≫
        τ.app (K.homology n) := by
  have hW :
      homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app ((K.truncGE a).truncLE b)) n ≫
        homologyMap (smartIntervalCoefficientIso K G a b).hom n =
      homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
        homologyMap
          (truncLEMap (truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) a) b) n := by
    rw [← homologyMap_comp, smartIntervalCoefficientIso_coefficient, homologyMap_comp]
  calc
    _ = homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
        homologyMap
          (truncLEMap (truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) a) b) n ≫
        (smartIntervalNativeHomologyIso ((G.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom ≫ ((K.sc n).mapHomologyIso G).hom := by
      simpa only [Category.assoc] using congrArg
        (fun t => t ≫ (smartIntervalNativeHomologyIso
          ((G.mapHomologicalComplex (.up ℤ)).obj K) a b n han hnb).hom ≫
          ((K.sc n).mapHomologyIso G).hom) hW
    _ = homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
        (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom ≫
        homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app K) n ≫
        ((K.sc n).mapHomologyIso G).hom := by
      simpa only [Category.assoc] using congrArg
        (fun t => homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
          t ≫ ((K.sc n).mapHomologyIso G).hom)
        (smartIntervalNativeHomologyIso_naturality
          ((τ.mapHomologicalComplex (.up ℤ)).app K) a b n han hnb)
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun t => homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
          (smartIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
            a b n han hnb).hom ≫ t)
        (nativeRetainedCoefficient_square K τ n)

/-- **A noninvertible coefficient map intertwines cointerval homology paths.**

For abelian C : Type uC and D : Type uD, with morphism universes vC and vD,
take additive F,G : C ⥤ D, arbitrary τ : F ⟶ G, and K : CochainComplex C ℤ
with a ≤ n ≤ b. Preserve the two cointerval diagrams for each functor and
the native left and right homology of K.sc n. For the actual cointerval
paths N_F and N_G,
\[
 H^n(\tau_{B K})\,N_G=N_F\,\tau_{H^nK}.
\]
The morphism on the right is the component of τ on the original homology.

Source: cointerval coefficient naturality and native mapNatTrans. -/
lemma retainedSmartDualInterval_homology_coefficient
    (K : CochainComplex C ℤ) {F G : C ⥤ D} [F.Additive] [G.Additive]
    (τ : F ⟶ G) (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b)
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) F]
    [PreservesLimit (parallelPair (K.sc b).g 0) F]
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) G]
    [PreservesLimit (parallelPair (K.sc b).g 0) G]
    [F.PreservesLeftHomologyOf (K.sc n)] [G.PreservesLeftHomologyOf (K.sc n)]
    [F.PreservesRightHomologyOf (K.sc n)] [G.PreservesRightHomologyOf (K.sc n)] :
    homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app ((K.truncLE b).truncGE a)) n ≫
        homologyMap (smartDualIntervalCoefficientIso K G a b).hom n ≫
        (smartCoIntervalNativeHomologyIso ((G.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom ≫ ((K.sc n).mapHomologyIso G).hom =
      homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
        (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom ≫ ((K.sc n).mapHomologyIso F).hom ≫
        τ.app (K.homology n) := by
  have hW :
      homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app ((K.truncLE b).truncGE a)) n ≫
        homologyMap (smartDualIntervalCoefficientIso K G a b).hom n =
      homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
        homologyMap
          (truncGEMap (truncLEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) b) a) n := by
    rw [← homologyMap_comp, smartDualIntervalCoefficientIso_coefficient, homologyMap_comp]
  calc
    _ = homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
        homologyMap
          (truncGEMap (truncLEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) b) a) n ≫
        (smartCoIntervalNativeHomologyIso ((G.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom ≫ ((K.sc n).mapHomologyIso G).hom := by
      simpa only [Category.assoc] using congrArg
        (fun t => t ≫ (smartCoIntervalNativeHomologyIso
          ((G.mapHomologicalComplex (.up ℤ)).obj K) a b n han hnb).hom ≫
          ((K.sc n).mapHomologyIso G).hom) hW
    _ = homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
        (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
          a b n han hnb).hom ≫
        homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app K) n ≫
        ((K.sc n).mapHomologyIso G).hom := by
      simpa only [Category.assoc] using congrArg
        (fun t => homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
          t ≫ ((K.sc n).mapHomologyIso G).hom)
        (smartCoIntervalNativeHomologyIso_naturality
          ((τ.mapHomologicalComplex (.up ℤ)).app K) a b n han hnb)
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun t => homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
          (smartCoIntervalNativeHomologyIso ((F.mapHomologicalComplex (.up ℤ)).obj K)
            a b n han hnb).hom ≫ t)
        (nativeRetainedCoefficient_square K τ n)

end CochainComplex
