/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationUniversalMorphisms
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationTermComparisons

/-!
# Actual coefficient morphisms for native smart truncations

An additive coefficient functor preserves the actual strict term support of a
smart truncation. The native universal lift/descent therefore constructs actual
complex morphisms in the two canonical directions. Their characteristic inclusion
or projection equations, source naturality, and arbitrary coefficient naturality
are proved using native complex morphisms. Kernel/cokernel preservation is not
needed to construct these comparisons; it is a separate hypothesis for isomorphy.

Source: native mapped-complex support preservation and the actual universal smart
truncation morphisms. Chain equations are already part of the native truncation maps.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Actual upper coefficient complex comparison.**
For the stated abelian categories and morphism universes, actual integer
cochain `K`, additive `F : C ⥤ D`, and `n : ℤ`, the canonical complex morphism is
\[
  F(\tau_{\le n}K)\longrightarrow\tau_{\le n}(FK).
\]
The source has actual strict upper support preserved by the additive functor.

Source: native mapped-complex support and the actual smart upper universal lift. -/
noncomputable def upperSmartCoefficientMorphism (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    (F.mapHomologicalComplex (.up ℤ)).obj (K.truncLE n) ⟶
      ((F.mapHomologicalComplex (.up ℤ)).obj K).truncLE n :=
  liftToSmartUpper ((F.mapHomologicalComplex (.up ℤ)).map (K.ιTruncLE n)) n

/-- **Characteristic native inclusion equation of the upper comparison.**
For the same actual `K,F,n` and abelian categories,
\[
  \eta^+_{F,K}\,\iota_{FK,n}=F(\iota_{K,n}).
\]
This is equality of actual complex morphisms, including every chain equation.

Source: the characteristic equation of the native smart upper universal lift. -/
@[reassoc]
lemma upperSmartCoefficientMorphism_comp_ι (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    upperSmartCoefficientMorphism K F n ≫
        ((F.mapHomologicalComplex (.up ℤ)).obj K).ιTruncLE n =
      (F.mapHomologicalComplex (.up ℤ)).map (K.ιTruncLE n) :=
  liftToSmartUpper_comp_ι _ n

/-- **Actual reverse lower coefficient complex comparison.**
For the same stated abelian categories and universes, actual `K`, additive `F`,
and integer cut `n`, the canonical morphism is
\[
  \tau_{\ge n}(FK)\longrightarrow F(\tau_{\ge n}K).
\]
Its target has the actual strict lower term support preserved by the additive functor.

Source: native mapped-complex support and the actual lower universal descent. -/
noncomputable def lowerSmartCoefficientMorphism (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE n ⟶
      (F.mapHomologicalComplex (.up ℤ)).obj (K.truncGE n) :=
  descendFromSmartLower ((F.mapHomologicalComplex (.up ℤ)).map (K.πTruncGE n)) n

/-- **Characteristic native projection equation of the lower comparison.**
For the same actual `K,F,n` and abelian categories,
\[
  \pi_{FK,n}\,\eta^-_{F,K}=F(\pi_{K,n}).
\]
No coefficient/truncation comparison is supplied as an expected isomorphism.

Source: the characteristic equation of the actual smart lower universal descent. -/
@[reassoc]
lemma π_comp_lowerSmartCoefficientMorphism (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K).πTruncGE n ≫
        lowerSmartCoefficientMorphism K F n =
      (F.mapHomologicalComplex (.up ℤ)).map (K.πTruncGE n) :=
  π_comp_descendFromSmartLower _ n

/-- **Source naturality of the actual upper coefficient comparison.**
For actual integer cochains `K,L`, original `f : K ⟶ L`, additive `F`, cut `n`,
and the stated abelian categories,
\[
  F(\tau_{\le n}f)\,\eta^+_{F,L}
    =\eta^+_{F,K}\,\tau_{\le n}(Ff).
\]

Source: native upper inclusion naturality and the actual characteristic comparison equations. -/
lemma upperSmartCoefficientMorphism_naturality {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    (F.mapHomologicalComplex (.up ℤ)).map (truncLEMap f n) ≫
        upperSmartCoefficientMorphism L F n =
      upperSmartCoefficientMorphism K F n ≫
        truncLEMap ((F.mapHomologicalComplex (.up ℤ)).map f) n := by
  apply (cancel_mono (((F.mapHomologicalComplex (.up ℤ)).obj L).ιTruncLE n)).1
  calc
    _ = (F.mapHomologicalComplex (.up ℤ)).map (truncLEMap f n) ≫
        (F.mapHomologicalComplex (.up ℤ)).map (L.ιTruncLE n) := by
      rw [Category.assoc, upperSmartCoefficientMorphism_comp_ι]
    _ = (F.mapHomologicalComplex (.up ℤ)).map (K.ιTruncLE n ≫ f) := by
      rw [← Functor.map_comp, ιTruncLE_naturality]
    _ = (upperSmartCoefficientMorphism K F n ≫
        ((F.mapHomologicalComplex (.up ℤ)).obj K).ιTruncLE n) ≫
        (F.mapHomologicalComplex (.up ℤ)).map f := by
      rw [Functor.map_comp, upperSmartCoefficientMorphism_comp_ι]
    _ = _ := by rw [Category.assoc, ← ιTruncLE_naturality, ← Category.assoc]

/-- **Source naturality of the actual lower coefficient comparison.**
For the same actual `K,L,f,F,n` and abelian categories,
\[
  \tau_{\ge n}(Ff)\,\eta^-_{F,L}
    =\eta^-_{F,K}\,F(\tau_{\ge n}f).
\]

Source: the native projection naturality and actual lower characteristic equations. -/
lemma lowerSmartCoefficientMorphism_naturality {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    truncGEMap ((F.mapHomologicalComplex (.up ℤ)).map f) n ≫
        lowerSmartCoefficientMorphism L F n =
      lowerSmartCoefficientMorphism K F n ≫
        (F.mapHomologicalComplex (.up ℤ)).map (truncGEMap f n) := by
  apply (cancel_epi (((F.mapHomologicalComplex (.up ℤ)).obj K).πTruncGE n)).1
  calc
    _ = (F.mapHomologicalComplex (.up ℤ)).map f ≫
        (F.mapHomologicalComplex (.up ℤ)).map (L.πTruncGE n) := by
      rw [← Category.assoc, πTruncGE_naturality, Category.assoc,
        π_comp_lowerSmartCoefficientMorphism]
    _ = (F.mapHomologicalComplex (.up ℤ)).map (K.πTruncGE n ≫ truncGEMap f n) := by
      rw [← Functor.map_comp, ← πTruncGE_naturality]
    _ = _ := by rw [Functor.map_comp, ← π_comp_lowerSmartCoefficientMorphism, Category.assoc]

/-- **Upper coefficient naturality for an arbitrary natural transformation.**
For actual integer cochain `K`, additive `F,G : C ⥤ D`, arbitrary `τ : F ⟶ G`,
integer cut `n`, and the stated abelian categories,
\[
  \tau_{\tau_{\le n}K}\,\eta^+_{G,K}
    =\eta^+_{F,K}\,\tau_{\le n}(\tau_K).
\]
The native mapped-complex coefficient maps retain their original direction and values.

Source: native coefficient naturality at the actual inclusion and upper lift uniqueness. -/
lemma upperSmartCoefficientMorphism_coefficient (K : CochainComplex C ℤ)
    {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) (n : ℤ) :
    (τ.mapHomologicalComplex (.up ℤ)).app (K.truncLE n) ≫
        upperSmartCoefficientMorphism K G n =
      upperSmartCoefficientMorphism K F n ≫
        truncLEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) n := by
  apply (cancel_mono (((G.mapHomologicalComplex (.up ℤ)).obj K).ιTruncLE n)).1
  calc
    _ = (F.mapHomologicalComplex (.up ℤ)).map (K.ιTruncLE n) ≫
        (τ.mapHomologicalComplex (.up ℤ)).app K := by
      rw [Category.assoc, upperSmartCoefficientMorphism_comp_ι,
        ← (τ.mapHomologicalComplex (.up ℤ)).naturality]
    _ = _ := by
      rw [Category.assoc, ιTruncLE_naturality, ← Category.assoc,
        upperSmartCoefficientMorphism_comp_ι]

/-- **Lower coefficient naturality for an arbitrary natural transformation.**
For the same actual `K`, additive `F,G`, natural `τ`, cut `n`, and categories,
\[
  \eta^-_{F,K}\,\tau_{\tau_{\ge n}K}
    =\tau_{\ge n}(\tau_K)\,\eta^-_{G,K}.
\]
No exactness or invertibility assumption is made on the coefficient transformation.

Source: native coefficient naturality at the actual projection and lower descent uniqueness. -/
lemma lowerSmartCoefficientMorphism_coefficient (K : CochainComplex C ℤ)
    {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) (n : ℤ) :
    lowerSmartCoefficientMorphism K F n ≫ (τ.mapHomologicalComplex (.up ℤ)).app (K.truncGE n) =
      truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) n ≫
        lowerSmartCoefficientMorphism K G n := by
  apply (cancel_epi (((F.mapHomologicalComplex (.up ℤ)).obj K).πTruncGE n)).1
  calc
    _ = (τ.mapHomologicalComplex (.up ℤ)).app K ≫
        (G.mapHomologicalComplex (.up ℤ)).map (K.πTruncGE n) := by
      rw [← Category.assoc, π_comp_lowerSmartCoefficientMorphism,
        (τ.mapHomologicalComplex (.up ℤ)).naturality]
    _ = _ := by
      rw [← Category.assoc, πTruncGE_naturality, Category.assoc,
        π_comp_lowerSmartCoefficientMorphism]

end CochainComplex
