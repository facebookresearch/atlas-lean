/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationUniversalMorphisms
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalStrictSupport

/-!
# The actual canonical morphism between the two native smart-cut orders

For an integer cochain complex, the original upper inclusion followed by the
original lower projection factors through the upper cut of the lower cut, by
actual upper support. Its target has actual lower support, so the factor descends
through the lower cut of the upper cut. This constructs the original interchange
chain map for all integer cuts. Its original inclusion/projection equation earns
uniqueness and source naturality without assuming a comparison map or Iso.

Source: native inclusions/projections and the actual universal smart lift/descent;
the two-cut factorization and its characteristic equations are derived here.
-/

@[expose] public section

universe v u

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **The original two native cuts have a canonical interchange chain map.**
For `K : CochainComplex C ℤ` in the abelian category `C`, and arbitrary integer
cuts `a,b`, factor the original `ι_b ≫ π_a` through the actual upper-supported
target and descend along the actual lower projection. This gives
\[
 z_K^{a,b}:\tau_{\ge a}\tau_{\le b}K\longrightarrow
   \tau_{\le b}\tau_{\ge a}K.
\]

Source: derived here by the actual universal lift and descent with native strict term support. -/
noncomputable def smartTruncationInterchange (K : CochainComplex C ℤ) (a b : ℤ) :
    (K.truncLE b).truncGE a ⟶ (K.truncGE a).truncLE b :=
  descendFromSmartLower (liftToSmartUpper (K.ιTruncLE b ≫ K.πTruncGE a) b) a

/-- **The interchange map retains both original inclusion and projection.**
For integer cochain `K` in abelian `C` and arbitrary cuts `a,b`, put
`L=τ≤b K`, `G=τ≥a K`, and let `z_K` be the actual interchange map. Then
\[
 \pi_a^L\,z_K^{a,b}\,\iota_b^G=\iota_b^K\,\pi_a^K.
\]

Source: derived here from the actual universal descent and upper-lift characteristics. -/
@[reassoc] lemma smartTruncationInterchange_characteristic (K : CochainComplex C ℤ)
    (a b : ℤ) :
    (K.truncLE b).πTruncGE a ≫ smartTruncationInterchange K a b ≫
        (K.truncGE a).ιTruncLE b = K.ιTruncLE b ≫ K.πTruncGE a := by
  rw [smartTruncationInterchange, ← Category.assoc, π_comp_descendFromSmartLower,
    liftToSmartUpper_comp_ι]

/-- **The original characteristic uniquely determines the interchange chain map.**
For integer cochain `K` in abelian `C`, cuts `a,b`, and an actual chain map
`f:τ≥a τ≤b K→τ≤b τ≥a K`, assume its original inclusion/projection equation
`π_a^L f ι_b^G=ι_b^K π_a^K`. Then
\[
 f=z_K^{a,b}.
\]

Source: derived here by the native epic projection and monic inclusion cancellations. -/
lemma smartTruncationInterchange_unique (K : CochainComplex C ℤ) (a b : ℤ)
    (f : (K.truncLE b).truncGE a ⟶ (K.truncGE a).truncLE b)
    (hf : (K.truncLE b).πTruncGE a ≫ f ≫ (K.truncGE a).ιTruncLE b =
      K.ιTruncLE b ≫ K.πTruncGE a) : f = smartTruncationInterchange K a b := by
  apply (cancel_epi ((K.truncLE b).πTruncGE a)).1
  apply (cancel_mono ((K.truncGE a).ιTruncLE b)).1
  calc
    _ = (K.truncLE b).πTruncGE a ≫ f ≫ (K.truncGE a).ιTruncLE b :=
      Category.assoc _ _ _
    _ = K.ιTruncLE b ≫ K.πTruncGE a := hf
    _ = (K.truncLE b).πTruncGE a ≫ smartTruncationInterchange K a b ≫
        (K.truncGE a).ιTruncLE b := (smartTruncationInterchange_characteristic K a b).symm
    _ = _ := (Category.assoc _ _ _).symm

/-- **The canonical interchange is natural in the original complex.**
For `φ:K→L` between integer cochain complexes in abelian `C` and arbitrary
cuts `a,b`, the original native maps of both cut orders commute:
\[
 \tau_{\ge a}\tau_{\le b}\varphi\,z_L^{a,b}
  =z_K^{a,b}\,\tau_{\le b}\tau_{\ge a}\varphi.
\]

Source: derived here from the original characteristic and native inclusion/projection naturality. -/
lemma smartTruncationInterchange_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (a b : ℤ) :
    truncGEMap (truncLEMap φ b) a ≫ smartTruncationInterchange L a b =
      smartTruncationInterchange K a b ≫ truncLEMap (truncGEMap φ a) b := by
  apply (cancel_epi ((K.truncLE b).πTruncGE a)).1
  apply (cancel_mono ((L.truncGE a).ιTruncLE b)).1
  calc
    _ = (((K.truncLE b).πTruncGE a ≫ truncGEMap (truncLEMap φ b) a) ≫
        smartTruncationInterchange L a b) ≫ (L.truncGE a).ιTruncLE b := by
      simp only [Category.assoc]
    _ = ((truncLEMap φ b ≫ (L.truncLE b).πTruncGE a) ≫
        smartTruncationInterchange L a b) ≫ (L.truncGE a).ιTruncLE b := by
      rw [πTruncGE_naturality]
    _ = truncLEMap φ b ≫ ((L.truncLE b).πTruncGE a ≫
        smartTruncationInterchange L a b ≫ (L.truncGE a).ιTruncLE b) := by
      simp only [Category.assoc]
    _ = truncLEMap φ b ≫ (L.ιTruncLE b ≫ L.πTruncGE a) := by
      rw [smartTruncationInterchange_characteristic]
    _ = (K.ιTruncLE b ≫ φ) ≫ L.πTruncGE a := by
      rw [← Category.assoc, ιTruncLE_naturality]
    _ = K.ιTruncLE b ≫ (K.πTruncGE a ≫ truncGEMap φ a) := by
      rw [Category.assoc, ← πTruncGE_naturality]
    _ = ((K.truncLE b).πTruncGE a ≫ smartTruncationInterchange K a b ≫
        (K.truncGE a).ιTruncLE b) ≫ truncGEMap φ a := by
      rw [smartTruncationInterchange_characteristic]
      simp only [Category.assoc]
    _ = (K.truncLE b).πTruncGE a ≫ smartTruncationInterchange K a b ≫
        (truncLEMap (truncGEMap φ a) b ≫ (L.truncGE a).ιTruncLE b) := by
      simp only [Category.assoc]
      rw [← ιTruncLE_naturality]
    _ = _ := by simp only [Category.assoc]

end CochainComplex
