/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalDualComparisons

/-!
# Original source and coefficient naturality of the reverse-order interval Iso

The reverse-order interval comparison inverts the actual left span leg. The
native source/coefficient naturality of the lower comparison, and the image under
the native lower functor of upper naturality, give both actual span squares.
Cancelling only the earned left-leg Iso proves naturality of the reverse-order
interval comparison. Coefficients may be noninvertible and need only the two
literal local preservation diagrams already used for this comparison.

Source: original native upper/lower comparison squares, the actual span
characteristic and native lower truncation functoriality.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The actual left reverse-order span leg is natural in the source complex.**
For abelian `C,D`, additive `Φ:C⥤D`, actual integer source map `φ:K→L`, and
cuts `a,b`, put `Bφ=τ≥a τ≤b φ` and `Cφ=τ≥a Φ(τ≤b φ)`. The native lower square gives
\[
 \ell'_K\,\Phi(B\varphi)=C\varphi\,\ell'_L.
\]

Source: the actual lower comparison's source square on the original upper-cut map. -/
lemma smartDualIntervalLeftLeg_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (Φ : C ⥤ D) [Φ.Additive] (a b : ℤ) :
    smartDualIntervalLeftLeg K Φ a b ≫
        (Φ.mapHomologicalComplex (.up ℤ)).map (truncGEMap (truncLEMap φ b) a) =
      truncGEMap ((Φ.mapHomologicalComplex (.up ℤ)).map (truncLEMap φ b)) a ≫
        smartDualIntervalLeftLeg L Φ a b :=
  (lowerSmartCoefficientMorphism_naturality (truncLEMap φ b) Φ a).symm

/-- **The actual right reverse-order span leg is natural in the source complex.**
For the same abelian categories, additive `Φ`, actual source map `φ:K→L` and
cuts `a,b`, put `Cφ=τ≥a Φ(τ≤b φ)` and `BΦφ=τ≥a τ≤b(Φφ)`. Then
\[
 C\varphi\,r'_L=r'_K\,B\Phi\varphi.
\]

Source: derived here by the native lower functor from the original upper source square. -/
lemma smartDualIntervalRightLeg_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (Φ : C ⥤ D) [Φ.Additive] (a b : ℤ) :
    truncGEMap ((Φ.mapHomologicalComplex (.up ℤ)).map (truncLEMap φ b)) a ≫
        smartDualIntervalRightLeg L Φ a b =
      smartDualIntervalRightLeg K Φ a b ≫
        truncGEMap (truncLEMap ((Φ.mapHomologicalComplex (.up ℤ)).map φ) b) a := by
  have h := congrArg ((embeddingUpIntGE a).truncGEFunctor D).map
    (upperSmartCoefficientMorphism_naturality φ Φ b)
  simpa only [Functor.map_comp] using h

/-- **The left actual span leg retains every noninvertible coefficient map.**
For abelian `C,D`, additive `Φ,Ψ:C⥤D`, arbitrary `τ:Φ⟶Ψ`, integer complex
`K` and cuts `a,b`, the original lower coefficient square gives
\[
 \ell'_\Phi\,\tau_{\tau_{\ge a}\tau_{\le b}K}
   =\tau_{\ge a}(\tau_{\tau_{\le b}K})\,\ell'_\Psi.
\]

Source: the actual lower coefficient square on the original upper-cut complex. -/
lemma smartDualIntervalLeftLeg_coefficient (K : CochainComplex C ℤ)
    {Φ Ψ : C ⥤ D} [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ) (a b : ℤ) :
    smartDualIntervalLeftLeg K Φ a b ≫
        (τ.mapHomologicalComplex (.up ℤ)).app ((K.truncLE b).truncGE a) =
      truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app (K.truncLE b)) a ≫
        smartDualIntervalLeftLeg K Ψ a b :=
  lowerSmartCoefficientMorphism_coefficient (K.truncLE b) τ a

/-- **The right actual span leg retains every noninvertible coefficient map.**
For the same abelian categories, additive coefficients, arbitrary `τ`, integer
`K,a,b`, the image of the actual upper coefficient square gives
\[
 \tau_{\ge a}(\tau_{\tau_{\le b}K})\,r'_\Psi
   =r'_\Phi\,\tau_{\ge a}\tau_{\le b}(\tau_K).
\]

Source: derived here by the native lower functor from original upper coefficient naturality. -/
lemma smartDualIntervalRightLeg_coefficient (K : CochainComplex C ℤ)
    {Φ Ψ : C ⥤ D} [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ) (a b : ℤ) :
    truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app (K.truncLE b)) a ≫
        smartDualIntervalRightLeg K Ψ a b =
      smartDualIntervalRightLeg K Φ a b ≫
        truncGEMap (truncLEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) b) a := by
  have h := congrArg ((embeddingUpIntGE a).truncGEFunctor D).map
    (upperSmartCoefficientMorphism_coefficient K τ b)
  simpa only [Functor.map_comp] using h

/-- **The locally earned reverse-order interval Iso is natural in the original source.**
For abelian `C,D`, additive `Φ:C⥤D`, actual `φ:K→L` and integer cuts `a,b`,
assume the original outgoing kernels at `b` and upper-cut incoming cokernels at
`a` of both complexes are preserved. Their actual reverse-order comparisons satisfy
\[
 \Phi(\tau_{\ge a}\tau_{\le b}\varphi)\,w'_L
   =w'_K\,\tau_{\ge a}\tau_{\le b}(\Phi\varphi).
\]

Source: derived here from the two actual span source squares and the earned left-leg Iso. -/
lemma smartDualIntervalCoefficientIso_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (Φ : C ⥤ D) [Φ.Additive] (a b : ℤ)
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) Φ]
    [PreservesLimit (parallelPair (K.sc b).g 0) Φ]
    [PreservesColimit (parallelPair ((L.truncLE b).sc a).f 0) Φ]
    [PreservesLimit (parallelPair (L.sc b).g 0) Φ] :
    (Φ.mapHomologicalComplex (.up ℤ)).map (truncGEMap (truncLEMap φ b) a) ≫
        (smartDualIntervalCoefficientIso L Φ a b).hom =
      (smartDualIntervalCoefficientIso K Φ a b).hom ≫
        truncGEMap (truncLEMap ((Φ.mapHomologicalComplex (.up ℤ)).map φ) b) a := by
  letI := smartDualIntervalLeftLeg_isIso K Φ a b
  apply (cancel_epi (smartDualIntervalLeftLeg K Φ a b)).1
  calc
    _ = (truncGEMap ((Φ.mapHomologicalComplex (.up ℤ)).map (truncLEMap φ b)) a ≫
        smartDualIntervalLeftLeg L Φ a b) ≫ (smartDualIntervalCoefficientIso L Φ a b).hom := by
      rw [← Category.assoc, smartDualIntervalLeftLeg_naturality]
    _ = truncGEMap ((Φ.mapHomologicalComplex (.up ℤ)).map (truncLEMap φ b)) a ≫
        smartDualIntervalRightLeg L Φ a b := by
      rw [Category.assoc, smartDualIntervalCoefficientIso_left_comp_hom]
    _ = smartDualIntervalRightLeg K Φ a b ≫
        truncGEMap (truncLEMap ((Φ.mapHomologicalComplex (.up ℤ)).map φ) b) a :=
      smartDualIntervalRightLeg_naturality φ Φ a b
    _ = (smartDualIntervalLeftLeg K Φ a b ≫ (smartDualIntervalCoefficientIso K Φ a b).hom) ≫
        truncGEMap (truncLEMap ((Φ.mapHomologicalComplex (.up ℤ)).map φ) b) a := by
      rw [smartDualIntervalCoefficientIso_left_comp_hom]
    _ = _ := Category.assoc _ _ _

/-- **The actual reverse-order interval Iso is natural for noninvertible coefficients.**
For abelian `C,D`, additive `Φ,Ψ:C⥤D`, arbitrary `τ:Φ⟶Ψ`, integer complex
`K` and cuts `a,b`, assume each coefficient preserves only the original outgoing
kernel at `b` and upper-cut incoming cokernel at `a`. Then
\[
 \tau_{\tau_{\ge a}\tau_{\le b}K}\,w'_\Psi
   =w'_\Phi\,\tau_{\ge a}\tau_{\le b}(\tau_K).
\]

Source: derived here from the actual span coefficient squares and its earned left-leg Iso. -/
lemma smartDualIntervalCoefficientIso_coefficient (K : CochainComplex C ℤ)
    {Φ Ψ : C ⥤ D} [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ) (a b : ℤ)
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) Φ]
    [PreservesLimit (parallelPair (K.sc b).g 0) Φ]
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) Ψ]
    [PreservesLimit (parallelPair (K.sc b).g 0) Ψ] :
    (τ.mapHomologicalComplex (.up ℤ)).app ((K.truncLE b).truncGE a) ≫
        (smartDualIntervalCoefficientIso K Ψ a b).hom =
      (smartDualIntervalCoefficientIso K Φ a b).hom ≫
        truncGEMap (truncLEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) b) a := by
  letI := smartDualIntervalLeftLeg_isIso K Φ a b
  apply (cancel_epi (smartDualIntervalLeftLeg K Φ a b)).1
  calc
    _ = (truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app (K.truncLE b)) a ≫
        smartDualIntervalLeftLeg K Ψ a b) ≫ (smartDualIntervalCoefficientIso K Ψ a b).hom := by
      rw [← Category.assoc, smartDualIntervalLeftLeg_coefficient]
    _ = truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app (K.truncLE b)) a ≫
        smartDualIntervalRightLeg K Ψ a b := by
      rw [Category.assoc, smartDualIntervalCoefficientIso_left_comp_hom]
    _ = smartDualIntervalRightLeg K Φ a b ≫
        truncGEMap (truncLEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) b) a :=
      smartDualIntervalRightLeg_coefficient K τ a b
    _ = (smartDualIntervalLeftLeg K Φ a b ≫ (smartDualIntervalCoefficientIso K Φ a b).hom) ≫
        truncGEMap (truncLEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) b) a := by
      rw [smartDualIntervalCoefficientIso_left_comp_hom]
    _ = _ := Category.assoc _ _ _

end CochainComplex
