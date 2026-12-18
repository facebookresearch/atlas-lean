/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.RetainedWindowHomology

/-!
# Successive coefficients on retained smart-window homology

Let F : C ⥤ D and G : D ⥤ E be additive between abelian categories.
The two-stage map is the actual composite G(W_F) ≫ W_G. Its source is
G(F(A K)) and its target is A(G(F K)); the analogous B composite uses the
opposite order of the two cuts.

The homology equations use native comparisons c_F and c_G at each displayed
complex. The final map on the uncut homology is (F ⋙ G).map E_K. No comparison
between Hⁿ(F L) and F(Hⁿ L) is supplied as arbitrary data.

Source: the retained-window coefficient squares and native short-complex
homology naturality for W_F.
-/

public section

universe uC vC uD vD uE vE

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {E : Type uE} [Category.{vE} E] [Abelian E]

private lemma nativeMappedHomology_stage (G : D ⥤ E) [G.Additive]
    {K L : CochainComplex D ℤ} (φ : K ⟶ L) (n : ℤ)
    [G.PreservesLeftHomologyOf (K.sc n)] [G.PreservesLeftHomologyOf (L.sc n)] :
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map φ) n ≫
        ((L.sc n).mapHomologyIso G).hom =
      ((K.sc n).mapHomologyIso G).hom ≫ G.map (homologyMap φ n) := by
  simpa only [] using
    (ShortComplex.mapHomologyIso_hom_naturality (F := G)
      (φ := (shortComplexFunctor D (.up ℤ) n).map φ))

/-- **Two coefficient stages retain the interval homology square.**

For abelian C : Type uC, D : Type uD, and E : Type uE, with morphism
universes vC, vD, and vE, let F : C ⥤ D and G : D ⥤ E be additive.
Take K : CochainComplex C ℤ and a ≤ n ≤ b. Assume the two interval cut
diagrams for F at K and for G at F K are preserved. Retain native left
homology preservation for F at K, K.truncGE a, and A K, and for G at
F K, (F K).truncGE a, A(F K), and F(A K). If T = G(W_F) ≫ W_G, then
\[
 H^n(T)\,E_{G F K}\,c_{G,F K}\,G(c_{F,K})
 =c_{G,F A K}\,G(c_{F,A K})\,(G\mathbin{\circ}F)(E_K).
\]
The final functor is the diagrammatic composite F ⋙ G.

Source: the two native retained-degree squares, composed through W_F. -/
lemma retainedSmartIntervalCoefficient_homology_twoStages
    (K : CochainComplex C ℤ) (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F]
    [PreservesColimit (parallelPair (K.sc a).f 0) F]
    [PreservesLimit
      (parallelPair ((((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE a).sc b).g 0) G]
    [PreservesColimit
      (parallelPair (((F.mapHomologicalComplex (.up ℤ)).obj K).sc a).f 0) G]
    [F.PreservesLeftHomologyOf (K.sc n)]
    [F.PreservesLeftHomologyOf ((K.truncGE a).sc n)]
    [F.PreservesLeftHomologyOf (((K.truncGE a).truncLE b).sc n)]
    [G.PreservesLeftHomologyOf (((F.mapHomologicalComplex (.up ℤ)).obj K).sc n)]
    [G.PreservesLeftHomologyOf
      ((((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE a).sc n)]
    [G.PreservesLeftHomologyOf
      (((((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE a).truncLE b).sc n)]
    [G.PreservesLeftHomologyOf
      (((F.mapHomologicalComplex (.up ℤ)).obj ((K.truncGE a).truncLE b)).sc n)] :
    homologyMap
        ((G.mapHomologicalComplex (.up ℤ)).map (smartIntervalCoefficientIso K F a b).hom ≫
          (smartIntervalCoefficientIso
            ((F.mapHomologicalComplex (.up ℤ)).obj K) G a b).hom) n ≫
        (smartIntervalNativeHomologyIso
          ((G.mapHomologicalComplex (.up ℤ)).obj
            ((F.mapHomologicalComplex (.up ℤ)).obj K)) a b n han hnb).hom ≫
        ((((F.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).hom ≫
        G.map ((K.sc n).mapHomologyIso F).hom =
      ((((F.mapHomologicalComplex (.up ℤ)).obj
          ((K.truncGE a).truncLE b)).sc n).mapHomologyIso G).hom ≫
        G.map ((((K.truncGE a).truncLE b).sc n).mapHomologyIso F).hom ≫
        (F ⋙ G).map (smartIntervalNativeHomologyIso K a b n han hnb).hom := by
  have hF := retainedSmartIntervalCoefficient_homology K F a b n han hnb
  have hG := retainedSmartIntervalCoefficient_homology
    ((F.mapHomologicalComplex (.up ℤ)).obj K) G a b n han hnb
  have hW := nativeMappedHomology_stage G (smartIntervalCoefficientIso K F a b).hom n
  calc
    _ = homologyMap
          ((G.mapHomologicalComplex (.up ℤ)).map (smartIntervalCoefficientIso K F a b).hom)
          n ≫
        ((homologyMap (smartIntervalCoefficientIso
            ((F.mapHomologicalComplex (.up ℤ)).obj K) G a b).hom n ≫
          (smartIntervalNativeHomologyIso
            ((G.mapHomologicalComplex (.up ℤ)).obj
              ((F.mapHomologicalComplex (.up ℤ)).obj K)) a b n han hnb).hom ≫
          ((((F.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).hom) ≫
          G.map ((K.sc n).mapHomologyIso F).hom) := by
      rw [homologyMap_comp]
      simp only [Category.assoc]
    _ = homologyMap
          ((G.mapHomologicalComplex (.up ℤ)).map (smartIntervalCoefficientIso K F a b).hom)
          n ≫
        ((((((((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE a).truncLE b).sc n)
              .mapHomologyIso G).hom ≫
          G.map (smartIntervalNativeHomologyIso
            ((F.mapHomologicalComplex (.up ℤ)).obj K) a b n han hnb).hom) ≫
          G.map ((K.sc n).mapHomologyIso F).hom) := by
      rw [hG]
    _ = (((homologyMap
          ((G.mapHomologicalComplex (.up ℤ)).map (smartIntervalCoefficientIso K F a b).hom)
          n ≫
          ((((((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE a).truncLE b).sc n)
            .mapHomologyIso G).hom) ≫
          G.map (smartIntervalNativeHomologyIso
            ((F.mapHomologicalComplex (.up ℤ)).obj K) a b n han hnb).hom) ≫
          G.map ((K.sc n).mapHomologyIso F).hom) := by
      simp only [Category.assoc]
    _ = (((((((F.mapHomologicalComplex (.up ℤ)).obj
            ((K.truncGE a).truncLE b)).sc n).mapHomologyIso G).hom ≫
          G.map (homologyMap (smartIntervalCoefficientIso K F a b).hom n)) ≫
          G.map (smartIntervalNativeHomologyIso
            ((F.mapHomologicalComplex (.up ℤ)).obj K) a b n han hnb).hom) ≫
          G.map ((K.sc n).mapHomologyIso F).hom) := by
      rw [hW]
    _ = ((((F.mapHomologicalComplex (.up ℤ)).obj
          ((K.truncGE a).truncLE b)).sc n).mapHomologyIso G).hom ≫
        G.map (homologyMap (smartIntervalCoefficientIso K F a b).hom n ≫
          (smartIntervalNativeHomologyIso
            ((F.mapHomologicalComplex (.up ℤ)).obj K) a b n han hnb).hom ≫
          ((K.sc n).mapHomologyIso F).hom) := by
      rw [G.map_comp, G.map_comp]
      simp only [Category.assoc]
    _ = ((((F.mapHomologicalComplex (.up ℤ)).obj
          ((K.truncGE a).truncLE b)).sc n).mapHomologyIso G).hom ≫
        G.map (((((K.truncGE a).truncLE b).sc n).mapHomologyIso F).hom ≫
          F.map (smartIntervalNativeHomologyIso K a b n han hnb).hom) := by
      rw [hF]
    _ = _ := by
      rw [G.map_comp]
      rfl

/-- **Two coefficient stages retain the cointerval homology square.**

Let C : Type uC, D : Type uD, and E : Type uE be abelian with morphism
universes vC, vD, and vE. For additive F : C ⥤ D and G : D ⥤ E, take
K : CochainComplex C ℤ and a ≤ n ≤ b. Preserve the two cointerval
diagrams for F at K and G at F K. Retain native left homology preservation
for F at K, K.truncLE b, B K, and for G at F K, (F K).truncLE b, B(F K),
and F(B K). With T = G(W_F) ≫ W_G,
\[
 H^n(T)\,E_{G F K}\,c_{G,F K}\,G(c_{F,K})
 =c_{G,F B K}\,G(c_{F,B K})\,(G\mathbin{\circ}F)(E_K).
\]
The diagrams and native comparisons are those of the displayed complexes.

Source: the cointerval squares and native homology naturality for W_F. -/
lemma retainedSmartDualIntervalCoefficient_homology_twoStages
    (K : CochainComplex C ℤ) (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b)
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) F]
    [PreservesLimit (parallelPair (K.sc b).g 0) F]
    [PreservesColimit
      (parallelPair ((((F.mapHomologicalComplex (.up ℤ)).obj K).truncLE b).sc a).f 0) G]
    [PreservesLimit
      (parallelPair (((F.mapHomologicalComplex (.up ℤ)).obj K).sc b).g 0) G]
    [F.PreservesLeftHomologyOf (K.sc n)]
    [F.PreservesLeftHomologyOf ((K.truncLE b).sc n)]
    [F.PreservesLeftHomologyOf (((K.truncLE b).truncGE a).sc n)]
    [G.PreservesLeftHomologyOf (((F.mapHomologicalComplex (.up ℤ)).obj K).sc n)]
    [G.PreservesLeftHomologyOf
      ((((F.mapHomologicalComplex (.up ℤ)).obj K).truncLE b).sc n)]
    [G.PreservesLeftHomologyOf
      (((((F.mapHomologicalComplex (.up ℤ)).obj K).truncLE b).truncGE a).sc n)]
    [G.PreservesLeftHomologyOf
      (((F.mapHomologicalComplex (.up ℤ)).obj ((K.truncLE b).truncGE a)).sc n)] :
    homologyMap
        ((G.mapHomologicalComplex (.up ℤ)).map (smartDualIntervalCoefficientIso K F a b).hom ≫
          (smartDualIntervalCoefficientIso
            ((F.mapHomologicalComplex (.up ℤ)).obj K) G a b).hom) n ≫
        (smartCoIntervalNativeHomologyIso
          ((G.mapHomologicalComplex (.up ℤ)).obj
            ((F.mapHomologicalComplex (.up ℤ)).obj K)) a b n han hnb).hom ≫
        ((((F.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).hom ≫
        G.map ((K.sc n).mapHomologyIso F).hom =
      ((((F.mapHomologicalComplex (.up ℤ)).obj
          ((K.truncLE b).truncGE a)).sc n).mapHomologyIso G).hom ≫
        G.map ((((K.truncLE b).truncGE a).sc n).mapHomologyIso F).hom ≫
        (F ⋙ G).map (smartCoIntervalNativeHomologyIso K a b n han hnb).hom := by
  have hF := retainedSmartDualIntervalCoefficient_homology K F a b n han hnb
  have hG := retainedSmartDualIntervalCoefficient_homology
    ((F.mapHomologicalComplex (.up ℤ)).obj K) G a b n han hnb
  have hW := nativeMappedHomology_stage G (smartDualIntervalCoefficientIso K F a b).hom n
  calc
    _ = homologyMap
          ((G.mapHomologicalComplex (.up ℤ)).map (smartDualIntervalCoefficientIso K F a b).hom)
          n ≫
        ((homologyMap (smartDualIntervalCoefficientIso
            ((F.mapHomologicalComplex (.up ℤ)).obj K) G a b).hom n ≫
          (smartCoIntervalNativeHomologyIso
            ((G.mapHomologicalComplex (.up ℤ)).obj
              ((F.mapHomologicalComplex (.up ℤ)).obj K)) a b n han hnb).hom ≫
          ((((F.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).hom) ≫
          G.map ((K.sc n).mapHomologyIso F).hom) := by
      rw [homologyMap_comp]
      simp only [Category.assoc]
    _ = homologyMap
          ((G.mapHomologicalComplex (.up ℤ)).map (smartDualIntervalCoefficientIso K F a b).hom)
          n ≫
        ((((((((F.mapHomologicalComplex (.up ℤ)).obj K).truncLE b).truncGE a).sc n)
              .mapHomologyIso G).hom ≫
          G.map (smartCoIntervalNativeHomologyIso
            ((F.mapHomologicalComplex (.up ℤ)).obj K) a b n han hnb).hom) ≫
          G.map ((K.sc n).mapHomologyIso F).hom) := by
      rw [hG]
    _ = (((homologyMap
          ((G.mapHomologicalComplex (.up ℤ)).map (smartDualIntervalCoefficientIso K F a b).hom)
          n ≫
          ((((((F.mapHomologicalComplex (.up ℤ)).obj K).truncLE b).truncGE a).sc n)
            .mapHomologyIso G).hom) ≫
          G.map (smartCoIntervalNativeHomologyIso
            ((F.mapHomologicalComplex (.up ℤ)).obj K) a b n han hnb).hom) ≫
          G.map ((K.sc n).mapHomologyIso F).hom) := by
      simp only [Category.assoc]
    _ = (((((((F.mapHomologicalComplex (.up ℤ)).obj
            ((K.truncLE b).truncGE a)).sc n).mapHomologyIso G).hom ≫
          G.map (homologyMap (smartDualIntervalCoefficientIso K F a b).hom n)) ≫
          G.map (smartCoIntervalNativeHomologyIso
            ((F.mapHomologicalComplex (.up ℤ)).obj K) a b n han hnb).hom) ≫
          G.map ((K.sc n).mapHomologyIso F).hom) := by
      rw [hW]
    _ = ((((F.mapHomologicalComplex (.up ℤ)).obj
          ((K.truncLE b).truncGE a)).sc n).mapHomologyIso G).hom ≫
        G.map (homologyMap (smartDualIntervalCoefficientIso K F a b).hom n ≫
          (smartCoIntervalNativeHomologyIso
            ((F.mapHomologicalComplex (.up ℤ)).obj K) a b n han hnb).hom ≫
          ((K.sc n).mapHomologyIso F).hom) := by
      rw [G.map_comp, G.map_comp]
      simp only [Category.assoc]
    _ = ((((F.mapHomologicalComplex (.up ℤ)).obj
          ((K.truncLE b).truncGE a)).sc n).mapHomologyIso G).hom ≫
        G.map (((((K.truncLE b).truncGE a).sc n).mapHomologyIso F).hom ≫
          F.map (smartCoIntervalNativeHomologyIso K a b n han hnb).hom) := by
      rw [hF]
    _ = _ := by
      rw [G.map_comp]
      rfl

end CochainComplex
