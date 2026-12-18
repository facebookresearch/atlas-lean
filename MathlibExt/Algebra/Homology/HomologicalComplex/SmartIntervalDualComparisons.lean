/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalCoefficientCospans
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationComparisonIsomorphisms

/-!
# The actual coefficient span for the other order of native cuts

For `τ≥a τ≤b K`, the original two coefficient comparison directions give a
common source `τ≥a(F(τ≤b K))`. The reverse lower comparison maps to the coefficient
image of the interval, and the lower truncation of the upper comparison maps to
the interval of the coefficient image. Their local preservation hypotheses are
the actual incoming cokernel of the upper-cut source and outgoing kernel of the
original source. This compares coefficients for the other order without asserting
an interchange isomorphism between the two different orders of native cuts.

Source: the actual coefficient comparisons and native lower truncation functor;
the span and the locally earned two-cut isomorphism are derived here.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The lower comparison is the first actual reverse-order span leg.**
For additive `F : C ⥤ D`, abelian categories, integer cochain `K` and cuts
`a,b`, apply the reverse lower comparison to the actual upper-cut complex:
\[
 \ell'_{F,K}:\tau_{\ge a}F(\tau_{\le b}K)
   \longrightarrow F(\tau_{\ge a}\tau_{\le b}K).
\]

Source: the actual lower coefficient morphism on the original upper-cut complex. -/
noncomputable def smartDualIntervalLeftLeg (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj (K.truncLE b)).truncGE a ⟶
      (F.mapHomologicalComplex (.up ℤ)).obj ((K.truncLE b).truncGE a) :=
  lowerSmartCoefficientMorphism (K.truncLE b) F a

/-- **The upper comparison gives the second actual reverse-order span leg.**
For the same additive `F`, abelian categories, integer cochain `K` and cuts,
the native lower functor maps the actual upper coefficient morphism to
\[
 r'_{F,K}:\tau_{\ge a}F(\tau_{\le b}K)
   \longrightarrow\tau_{\ge a}\tau_{\le b}(FK).
\]

Source: the native lower truncation map of the actual upper coefficient morphism. -/
noncomputable def smartDualIntervalRightLeg (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj (K.truncLE b)).truncGE a ⟶
      (((F.mapHomologicalComplex (.up ℤ)).obj K).truncLE b).truncGE a :=
  truncGEMap (upperSmartCoefficientMorphism K F b) a

/-- **The native reverse-order coefficient span.**
For additive `F : C ⥤ D`, abelian categories, integer cochain `K` and cuts
`a,b`, the two actual chain maps form the native finite span
\[
 F(\tau_{\ge a}\tau_{\le b}K)\xleftarrow{\ell'}
 \tau_{\ge a}F(\tau_{\le b}K)\xrightarrow{r'}
 \tau_{\ge a}\tau_{\le b}(FK).
\]

Source: derived here by the native span constructor from the original two legs. -/
noncomputable def smartDualIntervalCoefficientSpan (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ) :
    WalkingSpan ⥤ CochainComplex D ℤ :=
  span (smartDualIntervalLeftLeg K F a b) (smartDualIntervalRightLeg K F a b)

/-- **The actual incoming upper-cut cokernel inverts the first span leg.**
For additive `F : C ⥤ D`, abelian categories, integer cochain `K` and cuts,
assume preservation of the incoming cokernel at `a` of `K.truncLE b`. Then
\[
 F\text{ preserves }\operatorname{coker}(d^{a-1}_{\tau_{\le b}K})
 \Longrightarrow \ell'_{F,K}\text{ is invertible}.
\]

Source: the correct-sided local lower comparison for the actual upper-cut complex. -/
lemma smartDualIntervalLeftLeg_isIso (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ)
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) F] :
    IsIso (smartDualIntervalLeftLeg K F a b) :=
  isIso_lowerSmartCoefficientMorphism (K.truncLE b) F a

/-- **The original outgoing kernel inverts the second span leg.**
For the same additive `F`, abelian categories, integer cochain `K` and cuts,
assume preservation of the outgoing kernel of the original source at `b`. Then
\[
 F\text{ preserves }\ker(d^b_K)\Longrightarrow r'_{F,K}\text{ is invertible}.
\]

Source: the local upper comparison and native lower-functor preservation of isomorphisms. -/
lemma smartDualIntervalRightLeg_isIso (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ)
    [PreservesLimit (parallelPair (K.sc b).g 0) F] :
    IsIso (smartDualIntervalRightLeg K F a b) := by
  letI := isIso_upperSmartCoefficientMorphism K F b
  change IsIso (((embeddingUpIntGE a).truncGEFunctor D).map
    (upperSmartCoefficientMorphism K F b))
  infer_instance

/-- **The reverse-order interval coefficient isomorphism is earned locally.**
For additive `F : C ⥤ D`, abelian categories, integer cochain `K` and cuts,
assume preservation of the incoming upper-cut cokernel at `a` and of the
original outgoing kernel at `b`. The actual native span gives
\[
 w'_{F,K}=(\ell'_{F,K})^{-1}r'_{F,K}:
 F(\tau_{\ge a}\tau_{\le b}K)\simeq\tau_{\ge a}\tau_{\le b}(FK).
\]

Source: derived here by inverting the two earned original span legs. -/
noncomputable def smartDualIntervalCoefficientIso (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ)
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) F]
    [PreservesLimit (parallelPair (K.sc b).g 0) F] :
    (F.mapHomologicalComplex (.up ℤ)).obj ((K.truncLE b).truncGE a) ≅
      (((F.mapHomologicalComplex (.up ℤ)).obj K).truncLE b).truncGE a := by
  letI := smartDualIntervalLeftLeg_isIso K F a b
  letI := smartDualIntervalRightLeg_isIso K F a b
  exact (asIso (smartDualIntervalLeftLeg K F a b)).symm ≪≫
    asIso (smartDualIntervalRightLeg K F a b)

/-- **The reverse-order interval comparison retains its actual span equation.**
For additive `F : C ⥤ D`, abelian categories, integer `K,a,b`, and the two
actual local preservation conditions of the reverse-order comparison, one has
\[
 \ell'_{F,K}\,w'_{F,K}=r'_{F,K}.
\]

Source: derived here by cancellation of the earned left-leg inverse. -/
@[reassoc] lemma smartDualIntervalCoefficientIso_left_comp_hom (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (a b : ℤ)
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) F]
    [PreservesLimit (parallelPair (K.sc b).g 0) F] :
    smartDualIntervalLeftLeg K F a b ≫ (smartDualIntervalCoefficientIso K F a b).hom =
      smartDualIntervalRightLeg K F a b := by
  letI := smartDualIntervalLeftLeg_isIso K F a b
  dsimp [smartDualIntervalCoefficientIso]
  simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

end CochainComplex
