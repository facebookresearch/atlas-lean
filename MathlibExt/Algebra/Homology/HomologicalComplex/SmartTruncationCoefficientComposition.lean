/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationCoefficientMorphisms

/-!
# Actual composition coherence of coefficient/truncation morphisms

For two arbitrary additive coefficient functors, the native mapped-complex
composition isomorphism identifies the comparison for their composite with the
two successive actual comparisons. The proof uses only their characteristic
inclusion/projection equations and the native composition isomorphism; it adds no
kernel/cokernel or exactness assumption. Correct one-sided preservation may then
make these already-coherent maps isomorphisms.

Source: native `Functor.mapHomologicalComplexCompIso`, actual coefficient morphisms,
and native smart inclusion/projection naturality.
-/

@[expose] public section

universe vC uC vD uD vE uE

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {E : Type uE} [Category.{vE} E] [Abelian E]

/-- **Upper comparison of an actual composite coefficient functor.**
For the stated three abelian categories and morphism universes, actual integer
cochain `K`, additive `F : C ⥤ D`, additive `G : D ⥤ E`, cut `n`, and native
complex-composition chart `a`,
\[
  a_{\tau_{\le n}K}\,\eta^+_{FG,K}
   =G(\eta^+_{F,K})\,\eta^+_{G,FK}\,\tau_{\le n}(a_K).
\]
All complexes and maps are the actual native coefficient images.

Source: the characteristic upper inclusion equations and native complex-functor composition. -/
lemma upperSmartCoefficientMorphism_composition (K : CochainComplex C ℤ)
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] (n : ℤ) :
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app
        (K.truncLE n)) ≫ upperSmartCoefficientMorphism K (F ⋙ G) n =
      (G.mapHomologicalComplex (.up ℤ)).map (upperSmartCoefficientMorphism K F n) ≫
        upperSmartCoefficientMorphism ((F.mapHomologicalComplex (.up ℤ)).obj K) G n ≫
        truncLEMap ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
          (.up ℤ)).hom.app K) n := by
  let a := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)
  let FK := (F.mapHomologicalComplex (.up ℤ)).obj K
  let GFK := (G.mapHomologicalComplex (.up ℤ)).obj FK
  let FGK := ((F ⋙ G).mapHomologicalComplex (.up ℤ)).obj K
  apply (cancel_mono (FGK.ιTruncLE n)).1
  calc
    _ = a.hom.app (K.truncLE n) ≫
        ((F ⋙ G).mapHomologicalComplex (.up ℤ)).map (K.ιTruncLE n) := by
      rw [Category.assoc, upperSmartCoefficientMorphism_comp_ι]
    _ = ((F.mapHomologicalComplex (.up ℤ) ⋙ G.mapHomologicalComplex (.up ℤ)).map
        (K.ιTruncLE n)) ≫ a.hom.app K := (a.hom.naturality (K.ιTruncLE n)).symm
    _ = (G.mapHomologicalComplex (.up ℤ)).map
        (upperSmartCoefficientMorphism K F n ≫ FK.ιTruncLE n) ≫ a.hom.app K := by
      rw [upperSmartCoefficientMorphism_comp_ι]
      rfl
    _ = (G.mapHomologicalComplex (.up ℤ)).map (upperSmartCoefficientMorphism K F n) ≫
        ((G.mapHomologicalComplex (.up ℤ)).map (FK.ιTruncLE n) ≫ a.hom.app K) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (G.mapHomologicalComplex (.up ℤ)).map (upperSmartCoefficientMorphism K F n) ≫
        ((upperSmartCoefficientMorphism FK G n ≫ GFK.ιTruncLE n) ≫ a.hom.app K) := by
      rw [upperSmartCoefficientMorphism_comp_ι]
    _ = _ := by
      rw [Category.assoc, ← ιTruncLE_naturality, ← Category.assoc, ← Category.assoc]
      simp only [Category.assoc]

/-- **Lower comparison of an actual composite coefficient functor.**
For the same actual `K`, additive coefficient functors `F,G`, cut `n`, and native
composition chart `a`, the canonical reverse comparisons satisfy
\[
  \tau_{\ge n}(a_K)\,\eta^-_{FG,K}
   =\eta^-_{G,FK}\,G(\eta^-_{F,K})\,a_{\tau_{\ge n}K}.
\]
No exactness assumption is needed for this equation of actual complex morphisms.

Source: the actual projection characteristic equations and native composition-chart naturality. -/
lemma lowerSmartCoefficientMorphism_composition (K : CochainComplex C ℤ)
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] (n : ℤ) :
    truncGEMap ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
        (.up ℤ)).hom.app K) n ≫ lowerSmartCoefficientMorphism K (F ⋙ G) n =
      lowerSmartCoefficientMorphism ((F.mapHomologicalComplex (.up ℤ)).obj K) G n ≫
        (G.mapHomologicalComplex (.up ℤ)).map (lowerSmartCoefficientMorphism K F n) ≫
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app
          (K.truncGE n)) := by
  let a := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)
  let FK := (F.mapHomologicalComplex (.up ℤ)).obj K
  let GFK := (G.mapHomologicalComplex (.up ℤ)).obj FK
  apply (cancel_epi (GFK.πTruncGE n)).1
  calc
    _ = a.hom.app K ≫
        ((F ⋙ G).mapHomologicalComplex (.up ℤ)).map (K.πTruncGE n) := by
      rw [← Category.assoc, πTruncGE_naturality, Category.assoc,
        π_comp_lowerSmartCoefficientMorphism]
    _ = ((F.mapHomologicalComplex (.up ℤ) ⋙ G.mapHomologicalComplex (.up ℤ)).map
        (K.πTruncGE n)) ≫ a.hom.app (K.truncGE n) :=
      (a.hom.naturality (K.πTruncGE n)).symm
    _ = (G.mapHomologicalComplex (.up ℤ)).map
        (FK.πTruncGE n ≫ lowerSmartCoefficientMorphism K F n) ≫
        a.hom.app (K.truncGE n) := by
      rw [π_comp_lowerSmartCoefficientMorphism]
      rfl
    _ = ((G.mapHomologicalComplex (.up ℤ)).map (FK.πTruncGE n) ≫
        (G.mapHomologicalComplex (.up ℤ)).map (lowerSmartCoefficientMorphism K F n)) ≫
        a.hom.app (K.truncGE n) := by rw [Functor.map_comp]
    _ = _ := by
      rw [← π_comp_lowerSmartCoefficientMorphism, Category.assoc, Category.assoc]

end CochainComplex
