/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalCoefficientCospans
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationRefinements

/-!
# Original cut refinements commute with the actual coefficient comparisons

The actual upper and lower refinement morphisms retain the original inclusion
and projection. The coefficient comparison's characteristic equations therefore
make each refinement square commute without preservation assumptions. These
squares assemble into morphisms of the native interval cospan when either cut
is increased. All three vertices use the original cut maps; no comparison Iso,
replacement complex or desired commutation square is supplied as input.

Source: original refinement characteristics, actual smart coefficient
characteristics, and native cospan constructors; all cut squares are derived here.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Actual upper refinement commutes with the original coefficient comparison.**
For additive `F : C ⥤ D`, abelian categories, integer complex `K` and ordered
cuts `n ≤ m`, let `u` denote the native upper refinement and `c` the actual upper
coefficient comparison. Their original characteristic equations give
\[
 F(u^K_{n,m})\,c_m=c_n\,u^{FK}_{n,m}.
\]

Source: derived here by the original inclusion equations and native mono cancellation. -/
lemma upperSmartCoefficientMorphism_refinement (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n m : ℤ) (hnm : n ≤ m) :
    (F.mapHomologicalComplex (.up ℤ)).map (smartUpperRefinement K n m hnm) ≫
        upperSmartCoefficientMorphism K F m =
      upperSmartCoefficientMorphism K F n ≫
        smartUpperRefinement ((F.mapHomologicalComplex (.up ℤ)).obj K) n m hnm := by
  apply (cancel_mono (((F.mapHomologicalComplex (.up ℤ)).obj K).ιTruncLE m)).1
  calc
    _ = (F.mapHomologicalComplex (.up ℤ)).map (smartUpperRefinement K n m hnm) ≫
        (F.mapHomologicalComplex (.up ℤ)).map (K.ιTruncLE m) := by
      rw [Category.assoc, upperSmartCoefficientMorphism_comp_ι]
    _ = (F.mapHomologicalComplex (.up ℤ)).map
        (smartUpperRefinement K n m hnm ≫ K.ιTruncLE m) :=
      ((F.mapHomologicalComplex (.up ℤ)).map_comp _ _).symm
    _ = (F.mapHomologicalComplex (.up ℤ)).map (K.ιTruncLE n) := by
      rw [smartUpperRefinement_comp_ι]
    _ = upperSmartCoefficientMorphism K F n ≫
        ((F.mapHomologicalComplex (.up ℤ)).obj K).ιTruncLE n :=
      (upperSmartCoefficientMorphism_comp_ι K F n).symm
    _ = upperSmartCoefficientMorphism K F n ≫
        (smartUpperRefinement ((F.mapHomologicalComplex (.up ℤ)).obj K) n m hnm ≫
          ((F.mapHomologicalComplex (.up ℤ)).obj K).ιTruncLE m) := by
      rw [smartUpperRefinement_comp_ι]
    _ = _ := (Category.assoc _ _ _).symm

/-- **Actual lower refinement commutes with the original reverse coefficient comparison.**
For additive `F : C ⥤ D`, abelian categories, integer complex `K` and ordered
cuts `n ≤ m`, let `v` denote the native lower refinement and `d` the actual
reverse lower coefficient comparison. The original projection equations yield
\[
 d_n\,F(v^K_{n,m})=v^{FK}_{n,m}\,d_m.
\]

Source: derived here by the original projection equations and native epi cancellation. -/
lemma lowerSmartCoefficientMorphism_refinement (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n m : ℤ) (hnm : n ≤ m) :
    lowerSmartCoefficientMorphism K F n ≫
        (F.mapHomologicalComplex (.up ℤ)).map (smartLowerRefinement K n m hnm) =
      smartLowerRefinement ((F.mapHomologicalComplex (.up ℤ)).obj K) n m hnm ≫
        lowerSmartCoefficientMorphism K F m := by
  apply (cancel_epi (((F.mapHomologicalComplex (.up ℤ)).obj K).πTruncGE n)).1
  calc
    _ = (F.mapHomologicalComplex (.up ℤ)).map (K.πTruncGE n) ≫
        (F.mapHomologicalComplex (.up ℤ)).map (smartLowerRefinement K n m hnm) := by
      rw [← Category.assoc, π_comp_lowerSmartCoefficientMorphism]
    _ = (F.mapHomologicalComplex (.up ℤ)).map
        (K.πTruncGE n ≫ smartLowerRefinement K n m hnm) :=
      ((F.mapHomologicalComplex (.up ℤ)).map_comp _ _).symm
    _ = (F.mapHomologicalComplex (.up ℤ)).map (K.πTruncGE m) := by
      rw [π_comp_smartLowerRefinement]
    _ = ((F.mapHomologicalComplex (.up ℤ)).obj K).πTruncGE m ≫
        lowerSmartCoefficientMorphism K F m :=
      (π_comp_lowerSmartCoefficientMorphism K F m).symm
    _ = (((F.mapHomologicalComplex (.up ℤ)).obj K).πTruncGE n ≫
        smartLowerRefinement ((F.mapHomologicalComplex (.up ℤ)).obj K) n m hnm) ≫
          lowerSmartCoefficientMorphism K F m := by
      rw [π_comp_smartLowerRefinement]
    _ = _ := Category.assoc _ _ _

/-- **An upper-cut refinement of the actual interval coefficient cospan.**
For additive `F : C ⥤ D`, abelian categories, integer complex `K`, lower cut
`a`, and ordered upper cuts `b ≤ c`, use the original upper refinements on all
three actual cospan vertices. They commute with both original legs and give
\[
 \mathcal W_{F,K}^{a,b}\longrightarrow\mathcal W_{F,K}^{a,c}.
\]

Source: derived here from upper coefficient refinement and native refinement naturality. -/
noncomputable def smartIntervalUpperCutMap (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b c : ℤ) (hbc : b ≤ c) :
    smartIntervalCoefficientCospan K F a b ⟶ smartIntervalCoefficientCospan K F a c :=
  cospanHomMk
    (smartUpperRefinement ((F.mapHomologicalComplex (.up ℤ)).obj (K.truncGE a)) b c hbc)
    ((F.mapHomologicalComplex (.up ℤ)).map
      (smartUpperRefinement (K.truncGE a) b c hbc))
    (smartUpperRefinement (((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE a) b c hbc)
    (upperSmartCoefficientMorphism_refinement (K.truncGE a) F b c hbc).symm
    (smartUpperRefinement_naturality (lowerSmartCoefficientMorphism K F a) b c hbc)

/-- **A lower-cut refinement of the actual interval coefficient cospan.**
For additive `F : C ⥤ D`, abelian categories, integer complex `K`, ordered
lower cuts `a ≤ c`, and upper cut `b`, apply the original lower refinement and
then the native upper functor to all three actual vertices. This yields
\[
 \mathcal W_{F,K}^{a,b}\longrightarrow\mathcal W_{F,K}^{c,b}.
\]

Source: derived here from the actual lower coefficient refinement and upper naturality. -/
noncomputable def smartIntervalLowerCutMap (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a c b : ℤ) (hac : a ≤ c) :
    smartIntervalCoefficientCospan K F a b ⟶ smartIntervalCoefficientCospan K F c b := by
  refine cospanHomMk
    (truncLEMap ((F.mapHomologicalComplex (.up ℤ)).map
      (smartLowerRefinement K a c hac)) b)
    ((F.mapHomologicalComplex (.up ℤ)).map
      (truncLEMap (smartLowerRefinement K a c hac) b))
    (truncLEMap (smartLowerRefinement ((F.mapHomologicalComplex (.up ℤ)).obj K) a c hac) b)
    (upperSmartCoefficientMorphism_naturality (smartLowerRefinement K a c hac) F b).symm ?_
  have h := congrArg ((embeddingUpIntLE b).truncLEFunctor D).map
    (lowerSmartCoefficientMorphism_refinement K F a c hac)
  simpa only [Functor.map_comp] using h

end CochainComplex
