/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalCoefficientCospans
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationComparisonIsomorphisms

/-!
# Interval coefficient comparisons from two local preservation conditions

The two actual interval cospan legs are invertible if the coefficient functor
preserves the outgoing kernel at the upper degree of the lower-truncated complex
and the incoming cokernel at the original lower degree. Inverting only these
earned legs gives the actual comparison of the two-cut complex with coefficients.
The hypotheses concern these literal two diagrams; global exactness is not an
input. The characteristic equation earns source and coefficient naturality.

Source: the actual interval cospan and the correct-sided smart coefficient
isomorphisms; the two-cut isomorphism and its squares are derived here.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The outgoing kernel makes the left interval leg invertible.**
For additive `F : C ⥤ D`, abelian `C,D`, integer complex `K` and cuts `a,b`,
assume `F` preserves the kernel of the outgoing differential of `K.truncGE a`
at `b`. The actual upper coefficient comparison then gives
\[
 F\text{ preserves }\ker(d^b_{\tau_{\ge a}K})\Longrightarrow
 \ell_{F,K}^{a,b}\text{ is invertible}.
\]

Source: the proved full upper comparison at its actual local kernel diagram. -/
lemma smartIntervalLeftLeg_isIso (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F] :
    IsIso (smartIntervalLeftLeg K F a b) :=
  isIso_upperSmartCoefficientMorphism (K.truncGE a) F b

/-- **The incoming cokernel makes the right interval leg invertible.**
For the same additive `F`, abelian categories, integer complex `K` and cuts,
assume `F` preserves the cokernel of the original incoming differential at `a`.
The native upper functor preserves the resulting lower-comparison isomorphism:
\[
 F\text{ preserves }\operatorname{coker}(d^{a-1}_K)\Longrightarrow
 r_{F,K}^{a,b}\text{ is invertible}.
\]

Source: the proved local lower comparison and native functorial preservation of Iso. -/
lemma smartIntervalRightLeg_isIso (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ)
    [PreservesColimit (parallelPair (K.sc a).f 0) F] :
    IsIso (smartIntervalRightLeg K F a b) := by
  letI := isIso_lowerSmartCoefficientMorphism K F a
  change IsIso (((embeddingUpIntLE b).truncLEFunctor D).map
    (lowerSmartCoefficientMorphism K F a))
  infer_instance

/-- **The actual interval coefficient isomorphism from the two local diagrams.**
For additive `F : C ⥤ D`, abelian `C,D`, integer complex `K` and cuts `a,b`,
assume preservation of the outgoing kernel at `b` of `K.truncGE a` and of the
original incoming cokernel at `a`. Inverting the actual right cospan leg gives
\[
 w_{F,K}^{a,b}=\ell_{F,K}^{a,b}(r_{F,K}^{a,b})^{-1}:
 F(\tau_{\le b}\tau_{\ge a}K)\simeq\tau_{\le b}\tau_{\ge a}(FK).
\]

Source: derived here from the two earned cospan-leg isomorphisms. -/
noncomputable def smartIntervalCoefficientIso (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F]
    [PreservesColimit (parallelPair (K.sc a).f 0) F] :
    (F.mapHomologicalComplex (.up ℤ)).obj ((K.truncGE a).truncLE b) ≅
      (((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE a).truncLE b := by
  letI := smartIntervalLeftLeg_isIso K F a b
  letI := smartIntervalRightLeg_isIso K F a b
  exact asIso (smartIntervalLeftLeg K F a b) ≪≫
    (asIso (smartIntervalRightLeg K F a b)).symm

/-- **The actual interval comparison satisfies its cospan equation.**
For additive `F : C ⥤ D`, abelian categories, integer `K,a,b`, and the two
local kernel/cokernel preservation hypotheses of the comparison, its hom is
characterized by the original two actual cospan legs:
\[
 w_{F,K}^{a,b}\,r_{F,K}^{a,b}=\ell_{F,K}^{a,b}.
\]

Source: derived here by cancellation of the earned inverse of the right leg. -/
@[reassoc] lemma smartIntervalCoefficientIso_hom_comp_right (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F]
    [PreservesColimit (parallelPair (K.sc a).f 0) F] :
    (smartIntervalCoefficientIso K F a b).hom ≫ smartIntervalRightLeg K F a b =
      smartIntervalLeftLeg K F a b := by
  letI := smartIntervalRightLeg_isIso K F a b
  dsimp [smartIntervalCoefficientIso]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- **Source naturality of the locally earned interval isomorphism.**
For `φ : K ⟶ L`, additive `F : C ⥤ D`, abelian categories and cuts `a,b`,
assume the actual two local preservation conditions for each of `K,L`. With
`Uφ = τ≤b τ≥a φ`, the original source morphism commutes with the comparison:
\[
 F(U\varphi)\,w_{F,L}^{a,b}=w_{F,K}^{a,b}\,U(F\varphi).
\]

Source: derived here from both actual cospan source squares and the characteristic equation. -/
lemma smartIntervalCoefficientIso_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (F : C ⥤ D) [F.Additive] (a b : ℤ)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F]
    [PreservesColimit (parallelPair (K.sc a).f 0) F]
    [PreservesLimit (parallelPair ((L.truncGE a).sc b).g 0) F]
    [PreservesColimit (parallelPair (L.sc a).f 0) F] :
    (F.mapHomologicalComplex (.up ℤ)).map (truncLEMap (truncGEMap φ a) b) ≫
        (smartIntervalCoefficientIso L F a b).hom =
      (smartIntervalCoefficientIso K F a b).hom ≫
        truncLEMap (truncGEMap ((F.mapHomologicalComplex (.up ℤ)).map φ) a) b := by
  letI := smartIntervalRightLeg_isIso L F a b
  apply (cancel_mono (smartIntervalRightLeg L F a b)).1
  calc
    _ = (F.mapHomologicalComplex (.up ℤ)).map (truncLEMap (truncGEMap φ a) b) ≫
        smartIntervalLeftLeg L F a b := by
      rw [Category.assoc, smartIntervalCoefficientIso_hom_comp_right]
    _ = smartIntervalLeftLeg K F a b ≫
        truncLEMap ((F.mapHomologicalComplex (.up ℤ)).map (truncGEMap φ a)) b :=
      smartIntervalLeftLeg_naturality φ F a b
    _ = ((smartIntervalCoefficientIso K F a b).hom ≫
        smartIntervalRightLeg K F a b) ≫
        truncLEMap ((F.mapHomologicalComplex (.up ℤ)).map (truncGEMap φ a)) b := by
      rw [smartIntervalCoefficientIso_hom_comp_right]
    _ = (smartIntervalCoefficientIso K F a b).hom ≫
        (smartIntervalRightLeg K F a b ≫
          truncLEMap ((F.mapHomologicalComplex (.up ℤ)).map (truncGEMap φ a)) b) :=
      Category.assoc _ _ _
    _ = (smartIntervalCoefficientIso K F a b).hom ≫
        (truncLEMap (truncGEMap ((F.mapHomologicalComplex (.up ℤ)).map φ) a) b ≫
          smartIntervalRightLeg L F a b) := by
      rw [smartIntervalRightLeg_naturality]
    _ = _ := (Category.assoc _ _ _).symm

/-- **Noninvertible coefficient naturality of the interval isomorphism.**
For additive `F,G : C ⥤ D`, arbitrary `τ : F ⟶ G`, abelian categories and
integer `K,a,b`, assume the original local kernel and cokernel preservation for
both coefficient functors. The actual coefficient components satisfy
\[
 \tau_{\tau_{\le b}\tau_{\ge a}K}\,w_G
   =w_F\,\tau_{\le b}\tau_{\ge a}(\tau_K).
\]

Source: derived here from both actual cospan coefficient squares and their
characteristic equation. -/
lemma smartIntervalCoefficientIso_coefficient (K : CochainComplex C ℤ)
    {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) (a b : ℤ)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) F]
    [PreservesColimit (parallelPair (K.sc a).f 0) F]
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) G]
    [PreservesColimit (parallelPair (K.sc a).f 0) G] :
    (τ.mapHomologicalComplex (.up ℤ)).app ((K.truncGE a).truncLE b) ≫
        (smartIntervalCoefficientIso K G a b).hom =
      (smartIntervalCoefficientIso K F a b).hom ≫
        truncLEMap (truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) a) b := by
  letI := smartIntervalRightLeg_isIso K G a b
  apply (cancel_mono (smartIntervalRightLeg K G a b)).1
  calc
    _ = (τ.mapHomologicalComplex (.up ℤ)).app ((K.truncGE a).truncLE b) ≫
        smartIntervalLeftLeg K G a b := by
      rw [Category.assoc, smartIntervalCoefficientIso_hom_comp_right]
    _ = smartIntervalLeftLeg K F a b ≫
        truncLEMap ((τ.mapHomologicalComplex (.up ℤ)).app (K.truncGE a)) b :=
      smartIntervalLeftLeg_coefficient K τ a b
    _ = ((smartIntervalCoefficientIso K F a b).hom ≫
        smartIntervalRightLeg K F a b) ≫
        truncLEMap ((τ.mapHomologicalComplex (.up ℤ)).app (K.truncGE a)) b := by
      rw [smartIntervalCoefficientIso_hom_comp_right]
    _ = (smartIntervalCoefficientIso K F a b).hom ≫
        (smartIntervalRightLeg K F a b ≫
          truncLEMap ((τ.mapHomologicalComplex (.up ℤ)).app (K.truncGE a)) b) :=
      Category.assoc _ _ _
    _ = (smartIntervalCoefficientIso K F a b).hom ≫
        (truncLEMap (truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) a) b ≫
          smartIntervalRightLeg K G a b) := by
      rw [smartIntervalRightLeg_coefficient]
    _ = _ := (Category.assoc _ _ _).symm

end CochainComplex
