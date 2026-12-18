/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationInterchangeIsomorphisms

/-!
# Natural native all-cut interchange and retained interval homology

The actual all-cut interchange components assemble into a natural isomorphism of
the two native truncation functor orders. At a degree inside the literal interval,
the two original inclusion/projection homology comparisons are also natural in
the actual source complex, and give natural isomorphisms to the original homology
functor. These compare native complexes and native homology objects; no additive
coefficient functor is asserted to preserve homology without its actual hypotheses.

Source: the earned interchange component Isos, original characteristic equations,
native truncation naturality and the actual retained homology comparisons.
-/

@[expose] public section

universe v u

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **The two native smart-cut functor orders are naturally isomorphic at every cut.**
For the abelian category `C` with object world `u`, Hom world `v`, and arbitrary
integer cuts `a,b`, the actual original interchange gives
\[
 \tau_{\le b}\mathbin{;}\tau_{\ge a}\simeq
   \tau_{\ge a}\mathbin{;}\tau_{\le b}.
\]
Here `;` denotes functor composition in its original diagrammatic order, so the
left functor acts on `K` as `τ≥a(τ≤b K)`.

Source: derived here from the actual all-cut interchange Iso and original source naturality. -/
noncomputable def smartTruncationInterchangeNatIso (C : Type u)
    [Category.{v} C] [Abelian C] (a b : ℤ) :
    (embeddingUpIntLE b).truncLEFunctor C ⋙ (embeddingUpIntGE a).truncGEFunctor C ≅
      (embeddingUpIntGE a).truncGEFunctor C ⋙ (embeddingUpIntLE b).truncLEFunctor C :=
  NatIso.ofComponents (fun K => smartTruncationInterchangeIso K a b)
    (by intro K L φ; exact smartTruncationInterchange_naturality φ a b)

/-- **The retained interval homology comparison is natural in the original complex.**
For `φ:K→L` between integer cochains in abelian `C`, integer cuts `a,b` and
`a ≤ n ≤ b`, let `e` be the actual upper-after-lower homology comparison. Then
\[
 H^n(\tau_{\le b}\tau_{\ge a}\varphi)\,e_{L,n}^{a,b}
   =e_{K,n}^{a,b}\,H^n(\varphi).
\]

Source: derived here from original upper/lower homology characteristics and native naturality. -/
lemma smartIntervalNativeHomologyIso_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b) :
    homologyMap (truncLEMap (truncGEMap φ a) b) n ≫
        (smartIntervalNativeHomologyIso L a b n han hnb).hom =
      (smartIntervalNativeHomologyIso K a b n han hnb).hom ≫ homologyMap φ n := by
  letI := L.quasiIsoAt_πTruncGE a n han
  have hι := congrArg (fun f => homologyMap f n)
    (ιTruncLE_naturality (truncGEMap φ a) b)
  have hπ := congrArg (fun f => homologyMap f n) (πTruncGE_naturality φ a)
  simp only [homologyMap_comp] at hι hπ
  apply (cancel_mono (homologyMap (L.πTruncGE a) n)).1
  calc
    _ = homologyMap (truncLEMap (truncGEMap φ a) b) n ≫
        homologyMap ((L.truncGE a).ιTruncLE b) n := by
      rw [Category.assoc, smartIntervalNativeHomologyIso_comp_π]
    _ = homologyMap ((K.truncGE a).ιTruncLE b) n ≫ homologyMap (truncGEMap φ a) n := hι
    _ = ((smartIntervalNativeHomologyIso K a b n han hnb).hom ≫
        homologyMap (K.πTruncGE a) n) ≫ homologyMap (truncGEMap φ a) n := by
      rw [smartIntervalNativeHomologyIso_comp_π]
    _ = (smartIntervalNativeHomologyIso K a b n han hnb).hom ≫
        (homologyMap φ n ≫ homologyMap (L.πTruncGE a) n) := by
      rw [Category.assoc, hπ]
    _ = _ := (Category.assoc _ _ _).symm

/-- **The other retained interval homology comparison is equally natural.**
For the same abelian `C`, actual source map `φ:K→L`, cuts `a,b` and retained
degree `a ≤ n ≤ b`, let `e'` be the lower-after-upper homology comparison. Then
\[
 H^n(\tau_{\ge a}\tau_{\le b}\varphi)\,e'_{L,n}^{a,b}
   =e'_{K,n}^{a,b}\,H^n(\varphi).
\]

Source: derived here from the original upper-cut projection and upper inclusion characteristics. -/
lemma smartCoIntervalNativeHomologyIso_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b) :
    homologyMap (truncGEMap (truncLEMap φ b) a) n ≫
        (smartCoIntervalNativeHomologyIso L a b n han hnb).hom =
      (smartCoIntervalNativeHomologyIso K a b n han hnb).hom ≫ homologyMap φ n := by
  letI := (K.truncLE b).quasiIsoAt_πTruncGE a n han
  have hπ := congrArg (fun f => homologyMap f n)
    (πTruncGE_naturality (truncLEMap φ b) a)
  have hι := congrArg (fun f => homologyMap f n) (ιTruncLE_naturality φ b)
  simp only [homologyMap_comp] at hπ hι
  apply (cancel_epi (homologyMap ((K.truncLE b).πTruncGE a) n)).1
  calc
    _ = (homologyMap (truncLEMap φ b) n ≫
        homologyMap ((L.truncLE b).πTruncGE a) n) ≫
          (smartCoIntervalNativeHomologyIso L a b n han hnb).hom := by
      rw [← Category.assoc, hπ]
    _ = homologyMap (truncLEMap φ b) n ≫ homologyMap (L.ιTruncLE b) n := by
      rw [Category.assoc, π_comp_smartCoIntervalNativeHomologyIso]
    _ = homologyMap (K.ιTruncLE b) n ≫ homologyMap φ n := hι
    _ = (homologyMap ((K.truncLE b).πTruncGE a) n ≫
        (smartCoIntervalNativeHomologyIso K a b n han hnb).hom) ≫ homologyMap φ n := by
      rw [π_comp_smartCoIntervalNativeHomologyIso]
    _ = _ := Category.assoc _ _ _

/-- **The native retained homology functor is unchanged by the upper-after-lower interval.**
For abelian `C` with independent object/Hom worlds and integers `a,b,n` satisfying
`a ≤ n ≤ b`, the actual original interval comparison gives the natural isomorphism
\[
 K\longmapsto H^n(\tau_{\le b}\tau_{\ge a}K)\simeq H^n(K).
\]

Source: derived here from the actual retained interval homology Iso and its source square. -/
noncomputable def smartIntervalNativeHomologyNatIso (C : Type u)
    [Category.{v} C] [Abelian C] (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b) :
    ((embeddingUpIntGE a).truncGEFunctor C ⋙ (embeddingUpIntLE b).truncLEFunctor C) ⋙
        homologyFunctor C (.up ℤ) n ≅ homologyFunctor C (.up ℤ) n :=
  NatIso.ofComponents (fun K => smartIntervalNativeHomologyIso K a b n han hnb)
    (by intro K L φ; exact smartIntervalNativeHomologyIso_naturality φ a b n han hnb)

/-- **The other native retained interval homology functor is unchanged as well.**
For the same abelian `C` and integers `a ≤ n ≤ b`, the original comparison for
the lower-after-upper cut order gives the natural isomorphism
\[
 K\longmapsto H^n(\tau_{\ge a}\tau_{\le b}K)\simeq H^n(K).
\]

Source: derived here from the other actual retained homology Iso and its native source square. -/
noncomputable def smartCoIntervalNativeHomologyNatIso (C : Type u)
    [Category.{v} C] [Abelian C] (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b) :
    ((embeddingUpIntLE b).truncLEFunctor C ⋙ (embeddingUpIntGE a).truncGEFunctor C) ⋙
        homologyFunctor C (.up ℤ) n ≅ homologyFunctor C (.up ℤ) n :=
  NatIso.ofComponents (fun K => smartCoIntervalNativeHomologyIso K a b n han hnb)
    (by intro K L φ; exact smartCoIntervalNativeHomologyIso_naturality φ a b n han hnb)

end CochainComplex
