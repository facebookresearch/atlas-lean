/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationCoefficientMorphisms
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# The actual coefficient cospan for two native smart cuts

Let `F : C ⥤ D` be additive between abelian categories and let `K` be an integer
cochain complex. The upper comparison and the image under the upper truncation
functor of the reverse lower comparison have a common target:
`τ≤b(F(τ≥a K))`. They give a native `WalkingCospan` diagram from `F(τ≤b τ≥a K)`
and `τ≤b τ≥a(FK)`. No inversion or exactness is required for this diagram.

Source: the previously constructed actual upper/lower complex comparisons and
the native upper truncation functor; all two-cut squares are derived here.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The mapped interval's actual upper comparison.**
For additive `F : C ⥤ D` between the abelian categories and integer cochain `K`,
put `L = F(τ≤b τ≥a K)` and `T = τ≤b(F(τ≥a K))`. The existing upper comparison
gives the first leg, with its actual complex chain equations:
\[
 \ell_{F,K}^{a,b}:L\longrightarrow T.
\]

Source: the actual native upper coefficient morphism, applied to `K.truncGE a`. -/
noncomputable def smartIntervalLeftLeg (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) :
    (F.mapHomologicalComplex (.up ℤ)).obj ((K.truncGE a).truncLE b) ⟶
      ((F.mapHomologicalComplex (.up ℤ)).obj (K.truncGE a)).truncLE b :=
  upperSmartCoefficientMorphism (K.truncGE a) F b

/-- **The original mapped interval's reverse lower comparison.**
For the same additive `F`, abelian `C,D`, integer complex `K` and cuts `a,b`,
put `R = τ≤b τ≥a(FK)` and `T = τ≤b(F(τ≥a K))`. Applying the native upper
functor to the actual reverse lower morphism gives
\[
 r_{F,K}^{a,b}:R\longrightarrow T.
\]

Source: the native upper truncation map of the actual lower coefficient morphism. -/
noncomputable def smartIntervalRightLeg (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) :
    (((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE a).truncLE b ⟶
      ((F.mapHomologicalComplex (.up ℤ)).obj (K.truncGE a)).truncLE b :=
  truncLEMap (lowerSmartCoefficientMorphism K F a) b

/-- **The native coefficient cospan of the two-cut interval.**
For additive `F : C ⥤ D` between abelian categories, integer cochain `K` and
cuts `a,b`, the two actual complex morphisms form a `WalkingCospan` diagram:
\[
 F(\tau_{\le b}\tau_{\ge a}K)\xrightarrow{\ell}
 \tau_{\le b}F(\tau_{\ge a}K)\xleftarrow{r}
 \tau_{\le b}\tau_{\ge a}(FK).
\]

Source: derived here by the native cospan constructor from the two actual legs. -/
noncomputable def smartIntervalCoefficientCospan (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) :
    WalkingCospan ⥤ CochainComplex D ℤ :=
  cospan (smartIntervalLeftLeg K F a b) (smartIntervalRightLeg K F a b)

/-- **Source naturality of the left interval leg.**
For `φ : K ⟶ L`, additive `F : C ⥤ D`, abelian `C,D`, and integer cuts `a,b`,
write `Uφ = τ≤b τ≥a φ` and `Mφ = τ≤b(F(τ≥a φ))`. Then
\[
 F(U\varphi)\,\ell_{F,L}=\ell_{F,K}\,M\varphi.
\]

Source: the actual upper comparison's native source-naturality square. -/
lemma smartIntervalLeftLeg_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) :
    (F.mapHomologicalComplex (.up ℤ)).map (truncLEMap (truncGEMap φ a) b) ≫
        smartIntervalLeftLeg L F a b =
      smartIntervalLeftLeg K F a b ≫
        truncLEMap ((F.mapHomologicalComplex (.up ℤ)).map (truncGEMap φ a)) b :=
  upperSmartCoefficientMorphism_naturality (truncGEMap φ a) F b

/-- **Source naturality of the right interval leg.**
For the same `φ : K ⟶ L`, additive `F`, abelian categories and integer cuts,
put `Mφ = τ≤b(F(τ≥a φ))` and `Vφ = τ≤b τ≥a(Fφ)`. The second square is
\[
 r_{F,K}\,M\varphi=V\varphi\,r_{F,L}.
\]

Source: derived here by the native upper functor from lower source naturality. -/
lemma smartIntervalRightLeg_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) :
    smartIntervalRightLeg K F a b ≫
        truncLEMap ((F.mapHomologicalComplex (.up ℤ)).map (truncGEMap φ a)) b =
      truncLEMap (truncGEMap ((F.mapHomologicalComplex (.up ℤ)).map φ) a) b ≫
        smartIntervalRightLeg L F a b := by
  have h := congrArg ((embeddingUpIntLE b).truncLEFunctor D).map
    (lowerSmartCoefficientMorphism_naturality φ F a)
  simpa only [Functor.map_comp] using h.symm

/-- **Coefficient naturality of the left interval leg.**
For additive `F,G : C ⥤ D` between abelian categories and an arbitrary
`τ : F ⟶ G`, let `K` be an integer complex and `a,b` its two cuts. Then
\[
 \tau_{\tau_{\le b}\tau_{\ge a}K}\,\ell_G
   =\ell_F\,\tau_{\le b}(\tau_{\tau_{\ge a}K}).
\]

Source: the actual upper coefficient-naturality square, with the original lower cut. -/
lemma smartIntervalLeftLeg_coefficient (K : CochainComplex C ℤ)
    {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) (a b : ℤ) :
    (τ.mapHomologicalComplex (.up ℤ)).app ((K.truncGE a).truncLE b) ≫
        smartIntervalLeftLeg K G a b =
      smartIntervalLeftLeg K F a b ≫
        truncLEMap ((τ.mapHomologicalComplex (.up ℤ)).app (K.truncGE a)) b :=
  upperSmartCoefficientMorphism_coefficient (K.truncGE a) τ b

/-- **Coefficient naturality of the right interval leg.**
For the same additive `F,G`, arbitrary coefficient map `τ : F ⟶ G`, abelian
categories, integer complex `K` and cuts `a,b`, the actual lower square gives
\[
 r_F\,\tau_{\le b}(\tau_{\tau_{\ge a}K})
  =\tau_{\le b}\tau_{\ge a}(\tau_K)\,r_G.
\]

Source: derived here by the native upper functor from lower coefficient naturality. -/
lemma smartIntervalRightLeg_coefficient (K : CochainComplex C ℤ)
    {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) (a b : ℤ) :
    smartIntervalRightLeg K F a b ≫
        truncLEMap ((τ.mapHomologicalComplex (.up ℤ)).app (K.truncGE a)) b =
      truncLEMap (truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) a) b ≫
        smartIntervalRightLeg K G a b := by
  have h := congrArg ((embeddingUpIntLE b).truncLEFunctor D).map
    (lowerSmartCoefficientMorphism_coefficient K τ a)
  simpa only [Functor.map_comp] using h

/-- **An actual source morphism of interval cospans.**
For `φ : K ⟶ L`, additive `F : C ⥤ D`, abelian categories and integer cuts,
the maps on the three original vertices commute with both original legs:
\[
 \mathcal W_{F,K}^{a,b}\longrightarrow\mathcal W_{F,L}^{a,b}.
\]

Source: derived here from the two source squares using native `cospanHomMk`. -/
noncomputable def smartIntervalCospanSourceMap {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) :
    smartIntervalCoefficientCospan K F a b ⟶ smartIntervalCoefficientCospan L F a b :=
  cospanHomMk
    (truncLEMap ((F.mapHomologicalComplex (.up ℤ)).map (truncGEMap φ a)) b)
    ((F.mapHomologicalComplex (.up ℤ)).map (truncLEMap (truncGEMap φ a) b))
    (truncLEMap (truncGEMap ((F.mapHomologicalComplex (.up ℤ)).map φ) a) b)
    (smartIntervalLeftLeg_naturality φ F a b).symm
    (smartIntervalRightLeg_naturality φ F a b)

/-- **An actual noninvertible coefficient morphism of interval cospans.**
For additive `F,G : C ⥤ D`, arbitrary `τ : F ⟶ G`, abelian categories,
integer cochain `K` and cuts `a,b`, the actual components form
\[
 \mathcal W_{F,K}^{a,b}\longrightarrow\mathcal W_{G,K}^{a,b}.
\]

Source: derived here from the two coefficient squares using native `cospanHomMk`. -/
noncomputable def smartIntervalCospanCoefficientMap (K : CochainComplex C ℤ)
    {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) (a b : ℤ) :
    smartIntervalCoefficientCospan K F a b ⟶ smartIntervalCoefficientCospan K G a b :=
  cospanHomMk
    (truncLEMap ((τ.mapHomologicalComplex (.up ℤ)).app (K.truncGE a)) b)
    ((τ.mapHomologicalComplex (.up ℤ)).app ((K.truncGE a).truncLE b))
    (truncLEMap (truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) a) b)
    (smartIntervalLeftLeg_coefficient K τ a b).symm
    (smartIntervalRightLeg_coefficient K τ a b)

end CochainComplex
