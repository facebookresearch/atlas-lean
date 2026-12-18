/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationInterchangeIsomorphisms
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalLocalComparisons
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalDualComparisons

/-!
# The actual coefficient hexagon of the all-cut native interchange

The original upper/lower coefficient maps have opposite orientations. Their
native interval cospan and reverse-order span therefore give a common source and
target for the original interchange before and after coefficients. The resulting
hexagon commutes for every additive coefficient functor, without preservation
assumptions. If the four literal local kernel/cokernel diagrams make both interval
coefficient comparisons invertible, the hexagon reduces to their actual natural
square with the native all-cut interchange. No homology-preservation conclusion
or desired comparison square is supplied as an input.

Source: the actual original inclusion/projection characteristics, native
truncation naturality and the original all-cut interchange chain map.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Every additive coefficient satisfies the actual all-cut interchange hexagon.**
For abelian `C,D`, additive `Φ:C⥤D`, integer cochain `K` and arbitrary cuts
`a,b`, let `ℓ,r` be the actual upper-after-lower cospan legs and `ℓ',r'` the
actual reverse-order span legs. Let `z_K,z_ΦK` be the original native interchange
maps. Their original chain maps satisfy
\[
 \ell'_{\Phi,K}\,\Phi(z_K)\,\ell_{\Phi,K}
   =r'_{\Phi,K}\,z_{\Phi K}\,r_{\Phi,K}.
\]
Both sides go from `τ≥a Φ(τ≤b K)` to `τ≤b Φ(τ≥a K)`. No coefficient kernel,
cokernel, exactness, or homology preservation is assumed.

Source: derived here by the native epic projection and monic inclusion characteristics. -/
@[reassoc] lemma smartTruncationCoefficientInterchange_hexagon (K : CochainComplex C ℤ)
    (Φ : C ⥤ D) [Φ.Additive] (a b : ℤ) :
    smartDualIntervalLeftLeg K Φ a b ≫
        (Φ.mapHomologicalComplex (.up ℤ)).map (smartTruncationInterchange K a b) ≫
          smartIntervalLeftLeg K Φ a b =
      smartDualIntervalRightLeg K Φ a b ≫
        smartTruncationInterchange ((Φ.mapHomologicalComplex (.up ℤ)).obj K) a b ≫
          smartIntervalRightLeg K Φ a b := by
  let F := Φ.mapHomologicalComplex (.up ℤ)
  let P := (F.obj (K.truncLE b)).πTruncGE a
  let I := (F.obj (K.truncGE a)).ιTruncLE b
  have hleft : P ≫ lowerSmartCoefficientMorphism (K.truncLE b) Φ a ≫
      F.map (smartTruncationInterchange K a b) ≫
        upperSmartCoefficientMorphism (K.truncGE a) Φ b ≫ I =
      F.map (K.ιTruncLE b) ≫ F.map (K.πTruncGE a) := by
    calc
      _ = (P ≫ lowerSmartCoefficientMorphism (K.truncLE b) Φ a) ≫
          F.map (smartTruncationInterchange K a b) ≫
            (upperSmartCoefficientMorphism (K.truncGE a) Φ b ≫ I) := by
        simp only [Category.assoc]
      _ = F.map ((K.truncLE b).πTruncGE a) ≫
          F.map (smartTruncationInterchange K a b) ≫
            F.map ((K.truncGE a).ιTruncLE b) := by
        rw [π_comp_lowerSmartCoefficientMorphism, upperSmartCoefficientMorphism_comp_ι]
      _ = F.map ((K.truncLE b).πTruncGE a ≫ smartTruncationInterchange K a b ≫
          (K.truncGE a).ιTruncLE b) := by
        rw [Functor.map_comp, Functor.map_comp]
      _ = F.map (K.ιTruncLE b ≫ K.πTruncGE a) := by
        rw [smartTruncationInterchange_characteristic]
      _ = _ := F.map_comp _ _
  have hright : P ≫ truncGEMap (upperSmartCoefficientMorphism K Φ b) a ≫
      smartTruncationInterchange (F.obj K) a b ≫
        truncLEMap (lowerSmartCoefficientMorphism K Φ a) b ≫ I =
      F.map (K.ιTruncLE b) ≫ F.map (K.πTruncGE a) := by
    calc
      _ = (P ≫ truncGEMap (upperSmartCoefficientMorphism K Φ b) a) ≫
          smartTruncationInterchange (F.obj K) a b ≫
            (truncLEMap (lowerSmartCoefficientMorphism K Φ a) b ≫ I) := by
        simp only [Category.assoc]
      _ = (upperSmartCoefficientMorphism K Φ b ≫ ((F.obj K).truncLE b).πTruncGE a) ≫
          smartTruncationInterchange (F.obj K) a b ≫
            (((F.obj K).truncGE a).ιTruncLE b ≫ lowerSmartCoefficientMorphism K Φ a) := by
        rw [πTruncGE_naturality, ιTruncLE_naturality]
      _ = upperSmartCoefficientMorphism K Φ b ≫
          (((F.obj K).truncLE b).πTruncGE a ≫ smartTruncationInterchange (F.obj K) a b ≫
            ((F.obj K).truncGE a).ιTruncLE b) ≫ lowerSmartCoefficientMorphism K Φ a := by
        simp only [Category.assoc]
      _ = upperSmartCoefficientMorphism K Φ b ≫
          ((F.obj K).ιTruncLE b ≫ (F.obj K).πTruncGE a) ≫
            lowerSmartCoefficientMorphism K Φ a := by
        rw [smartTruncationInterchange_characteristic]
      _ = (upperSmartCoefficientMorphism K Φ b ≫ (F.obj K).ιTruncLE b) ≫
          ((F.obj K).πTruncGE a ≫ lowerSmartCoefficientMorphism K Φ a) := by
        simp only [Category.assoc]
      _ = _ := by
        rw [upperSmartCoefficientMorphism_comp_ι, π_comp_lowerSmartCoefficientMorphism]
  apply (cancel_epi P).1
  apply (cancel_mono I).1
  simpa only [smartDualIntervalLeftLeg, smartDualIntervalRightLeg,
    smartIntervalLeftLeg, smartIntervalRightLeg, Category.assoc] using hleft.trans hright.symm

/-- **The locally earned coefficient Isos commute with the actual all-cut interchange.**
For abelian `C,D`, additive `Φ:C⥤D`, integer cochain `K` and cuts `a,b`,
assume preservation of the cospan's original incoming cokernel and lower-cut
outgoing kernel, and of the span's upper-cut incoming cokernel and original
outgoing kernel. For the actual two interval coefficient Isos `w,w'`, one has
\[
 \Phi(z_K)\,w_{\Phi,K}=w'_{\Phi,K}\,z_{\Phi K}.
\]
Only the four displayed actual local diagrams are used.

Source: derived here by cancelling the earned span/cospan legs in the unconditional hexagon. -/
lemma smartTruncationCoefficientInterchange_local_square (K : CochainComplex C ℤ)
    (Φ : C ⥤ D) [Φ.Additive] (a b : ℤ)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) Φ]
    [PreservesColimit (parallelPair (K.sc a).f 0) Φ]
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) Φ]
    [PreservesLimit (parallelPair (K.sc b).g 0) Φ] :
    (Φ.mapHomologicalComplex (.up ℤ)).map (smartTruncationInterchange K a b) ≫
        (smartIntervalCoefficientIso K Φ a b).hom =
      (smartDualIntervalCoefficientIso K Φ a b).hom ≫
        smartTruncationInterchange ((Φ.mapHomologicalComplex (.up ℤ)).obj K) a b := by
  letI := smartDualIntervalLeftLeg_isIso K Φ a b
  letI := smartIntervalRightLeg_isIso K Φ a b
  apply (cancel_epi (smartDualIntervalLeftLeg K Φ a b)).1
  apply (cancel_mono (smartIntervalRightLeg K Φ a b)).1
  calc
    _ = smartDualIntervalLeftLeg K Φ a b ≫
        (Φ.mapHomologicalComplex (.up ℤ)).map (smartTruncationInterchange K a b) ≫
          smartIntervalLeftLeg K Φ a b := by
      rw [Category.assoc, Category.assoc, smartIntervalCoefficientIso_hom_comp_right]
    _ = smartDualIntervalRightLeg K Φ a b ≫
        smartTruncationInterchange ((Φ.mapHomologicalComplex (.up ℤ)).obj K) a b ≫
          smartIntervalRightLeg K Φ a b :=
      smartTruncationCoefficientInterchange_hexagon K Φ a b
    _ = (smartDualIntervalLeftLeg K Φ a b ≫
        (smartDualIntervalCoefficientIso K Φ a b).hom) ≫
          smartTruncationInterchange ((Φ.mapHomologicalComplex (.up ℤ)).obj K) a b ≫
            smartIntervalRightLeg K Φ a b := by
      rw [smartDualIntervalCoefficientIso_left_comp_hom]
    _ = _ := by simp only [Category.assoc]

/-- **The two locally earned coefficient transport paths are equal as actual Isos.**
For the same abelian categories, additive `Φ`, integer `K,a,b` and four actual
local preservation diagrams, the native mapped interchange and the two original
coefficient Isos give the same original Iso:
\[
 \Phi(Z_K)\mathbin{;}w_{\Phi,K}=w'_{\Phi,K}\mathbin{;}Z_{\Phi K}.
\]

Source: the actual local square and extensionality of the already-earned isomorphisms. -/
lemma smartTruncationCoefficientInterchange_local_iso_eq (K : CochainComplex C ℤ)
    (Φ : C ⥤ D) [Φ.Additive] (a b : ℤ)
    [PreservesLimit (parallelPair ((K.truncGE a).sc b).g 0) Φ]
    [PreservesColimit (parallelPair (K.sc a).f 0) Φ]
    [PreservesColimit (parallelPair ((K.truncLE b).sc a).f 0) Φ]
    [PreservesLimit (parallelPair (K.sc b).g 0) Φ] :
    (Φ.mapHomologicalComplex (.up ℤ)).mapIso (smartTruncationInterchangeIso K a b) ≪≫
        smartIntervalCoefficientIso K Φ a b =
      smartDualIntervalCoefficientIso K Φ a b ≪≫
        smartTruncationInterchangeIso ((Φ.mapHomologicalComplex (.up ℤ)).obj K) a b := by
  apply Iso.ext
  exact smartTruncationCoefficientInterchange_local_square K Φ a b

end CochainComplex
