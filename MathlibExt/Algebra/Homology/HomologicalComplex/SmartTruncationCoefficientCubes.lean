/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationCoefficientInterchange
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartDualIntervalNaturality

/-!
# Original noninvertible coefficient cubes for all-cut interchange

There are two actual paths from the coefficient image of the reverse-order
interval to the direct-order interval of the coefficient image. The first uses
the mapped original interchange and the direct-order comparison; the second uses
the reverse-order comparison and the interchange of the mapped complex. Their
coefficient squares require only the local diagrams of the comparison each path
uses. A mixed cube needs both paths only for its initial coefficient, so it adds
no unnecessary reverse-order preservation hypothesis on the terminal coefficient.

Source: actual coefficient naturality, the original interchange naturality and
the earned local comparison square; all cube identities are derived here.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Noninvertible coefficients retain the mapped-original interchange path.**
For abelian `C,D`, additive `Φ,Ψ:C⥤D`, arbitrary `τ:Φ⟶Ψ`, integer cochain
`K` and cuts `a,b`, assume only the direct-order comparison's two actual local
preservation diagrams for each coefficient. Put `A=τ≤b τ≥a`, `B=τ≥a τ≤b`.
The original mapped-interchange path is coefficient-natural:
\[
 \tau_{BK}\,\Psi(z_K)\,w_\Psi
   =\Phi(z_K)\,w_\Phi\,A(\tau_K).
\]

Source: derived here from actual coefficient naturality and the direct-order comparison square. -/
lemma smartTruncationMappedPath_coefficient (K : CochainComplex C ℤ)
    {Φ Ψ : C ⥤ D} [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ) (a b : ℤ)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) Φ]
    [PreservesColimit (parallelPair (K.sc a).f 0) Φ]
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) Ψ]
    [PreservesColimit (parallelPair (K.sc a).f 0) Ψ] :
    (τ.mapHomologicalComplex (.up ℤ)).app ((K.truncLE b).truncGE a) ≫
        (Ψ.mapHomologicalComplex (.up ℤ)).map (smartTruncationInterchange K a b) ≫
          (smartIntervalCoefficientIso K Ψ a b).hom =
      (Φ.mapHomologicalComplex (.up ℤ)).map (smartTruncationInterchange K a b) ≫
        (smartIntervalCoefficientIso K Φ a b).hom ≫
          truncLEMap (truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) a) b := by
  have hτ := (τ.mapHomologicalComplex (.up ℤ)).naturality
    (smartTruncationInterchange K a b)
  calc
    _ = ((τ.mapHomologicalComplex (.up ℤ)).app ((K.truncLE b).truncGE a) ≫
        (Ψ.mapHomologicalComplex (.up ℤ)).map (smartTruncationInterchange K a b)) ≫
          (smartIntervalCoefficientIso K Ψ a b).hom := (Category.assoc _ _ _).symm
    _ = ((Φ.mapHomologicalComplex (.up ℤ)).map (smartTruncationInterchange K a b) ≫
        (τ.mapHomologicalComplex (.up ℤ)).app ((K.truncGE a).truncLE b)) ≫
          (smartIntervalCoefficientIso K Ψ a b).hom := by rw [hτ]
    _ = (Φ.mapHomologicalComplex (.up ℤ)).map (smartTruncationInterchange K a b) ≫
        ((smartIntervalCoefficientIso K Φ a b).hom ≫
          truncLEMap (truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) a) b) := by
      rw [Category.assoc, smartIntervalCoefficientIso_coefficient]
    _ = _ := Category.assoc _ _ _

/-- **Noninvertible coefficients retain the mapped-complex interchange path.**
For the same abelian categories, additive coefficients, arbitrary `τ`, integer
`K,a,b`, assume only the reverse-order comparison's actual upper-cut incoming
cokernel and original outgoing kernel preservation for each coefficient. Then
\[
 \tau_{BK}\,w'_\Psi\,z_{\Psi K}
   =w'_\Phi\,z_{\Phi K}\,A(\tau_K).
\]

Source: derived here from reverse-order coefficient naturality and original
interchange naturality. -/
lemma smartTruncationMappedComplexPath_coefficient (K : CochainComplex C ℤ)
    {Φ Ψ : C ⥤ D} [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ) (a b : ℤ)
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) Φ]
    [PreservesLimit (parallelPair (K.sc b).g 0) Φ]
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) Ψ]
    [PreservesLimit (parallelPair (K.sc b).g 0) Ψ] :
    (τ.mapHomologicalComplex (.up ℤ)).app ((K.truncLE b).truncGE a) ≫
        (smartDualIntervalCoefficientIso K Ψ a b).hom ≫
          smartTruncationInterchange ((Ψ.mapHomologicalComplex (.up ℤ)).obj K) a b =
      (smartDualIntervalCoefficientIso K Φ a b).hom ≫
        smartTruncationInterchange ((Φ.mapHomologicalComplex (.up ℤ)).obj K) a b ≫
          truncLEMap (truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) a) b := by
  calc
    _ = ((τ.mapHomologicalComplex (.up ℤ)).app ((K.truncLE b).truncGE a) ≫
        (smartDualIntervalCoefficientIso K Ψ a b).hom) ≫
          smartTruncationInterchange ((Ψ.mapHomologicalComplex (.up ℤ)).obj K) a b :=
      (Category.assoc _ _ _).symm
    _ = ((smartDualIntervalCoefficientIso K Φ a b).hom ≫
        truncGEMap (truncLEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) b) a) ≫
          smartTruncationInterchange ((Ψ.mapHomologicalComplex (.up ℤ)).obj K) a b := by
      rw [smartDualIntervalCoefficientIso_coefficient]
    _ = (smartDualIntervalCoefficientIso K Φ a b).hom ≫
        (smartTruncationInterchange ((Φ.mapHomologicalComplex (.up ℤ)).obj K) a b ≫
          truncLEMap (truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) a) b) := by
      rw [Category.assoc, smartTruncationInterchange_naturality]
    _ = _ := Category.assoc _ _ _

/-- **The original mixed coefficient cube uses no extra terminal reverse-order hypothesis.**
For abelian `C,D`, additive `Φ,Ψ:C⥤D`, arbitrary `τ:Φ⟶Ψ`, integer `K,a,b`,
assume the direct-order comparison's two local diagrams for both coefficients,
and the reverse-order comparison's two local diagrams only for `Φ`. Then
\[
 \tau_{BK}\,\Psi(z_K)\,w_\Psi
   =w'_\Phi\,z_{\Phi K}\,A(\tau_K).
\]
Every path uses the original coefficient component and original interchange;
the terminal coefficient needs only the direct-order diagrams it actually uses.

Source: derived here from the actual coefficient path square and initial local
interchange square. -/
lemma smartTruncationInterchange_mixed_coefficient_cube (K : CochainComplex C ℤ)
    {Φ Ψ : C ⥤ D} [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ) (a b : ℤ)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) Φ]
    [PreservesColimit (parallelPair (K.sc a).f 0) Φ]
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) Ψ]
    [PreservesColimit (parallelPair (K.sc a).f 0) Ψ]
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) Φ]
    [PreservesLimit (parallelPair (K.sc b).g 0) Φ] :
    (τ.mapHomologicalComplex (.up ℤ)).app ((K.truncLE b).truncGE a) ≫
        (Ψ.mapHomologicalComplex (.up ℤ)).map (smartTruncationInterchange K a b) ≫
          (smartIntervalCoefficientIso K Ψ a b).hom =
      (smartDualIntervalCoefficientIso K Φ a b).hom ≫
        smartTruncationInterchange ((Φ.mapHomologicalComplex (.up ℤ)).obj K) a b ≫
          truncLEMap (truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) a) b := by
  calc
    _ = (Φ.mapHomologicalComplex (.up ℤ)).map (smartTruncationInterchange K a b) ≫
        (smartIntervalCoefficientIso K Φ a b).hom ≫
          truncLEMap (truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) a) b :=
      smartTruncationMappedPath_coefficient K τ a b
    _ = _ := by
      have h := congrArg (fun f => f ≫
        truncLEMap (truncGEMap ((τ.mapHomologicalComplex (.up ℤ)).app K) a) b)
        (smartTruncationCoefficientInterchange_local_square K Φ a b)
      simpa only [Category.assoc] using h

end CochainComplex
