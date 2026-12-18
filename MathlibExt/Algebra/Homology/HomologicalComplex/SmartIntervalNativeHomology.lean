/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationInterchangeMorphisms

/-!
# Native homology of the two smart-cut orders and the original interchange map

At a degree inside the actual integer interval, the original native truncation
projection and inclusion are quasi-isomorphisms at that degree. Their actual
homology maps give canonical isomorphisms from both cut orders to the original
homology object. The interchange characteristic identifies its homology map
through these canonical maps, and therefore earns invertibility in every retained
degree. Outside the interval both cut orders have zero homology by actual term
support. No coefficient exactness or derived-category existence is needed.

Source: native truncation quasi-isomorphisms at the original degree and the actual
interchange characteristic; both interval homology maps are derived here.
-/

@[expose] public section

universe v u

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **The upper-after-lower interval has the original homology in each retained degree.**
For integer cochain `K` in abelian `C`, cuts `a,b`, and degree `n` with
`a ≤ n ≤ b`, invert the original lower projection's actual homology map after
the upper inclusion's actual homology map. This gives
\[
 e_{K,n}^{a,b}:H^n(\tau_{\le b}\tau_{\ge a}K)\simeq H^n(K).
\]

Source: derived here from the native degreewise quasi-isomorphisms of the two original cuts. -/
noncomputable def smartIntervalNativeHomologyIso (K : CochainComplex C ℤ)
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b) :
    ((K.truncGE a).truncLE b).homology n ≅ K.homology n := by
  letI := K.quasiIsoAt_πTruncGE a n han
  letI := (K.truncGE a).quasiIsoAt_ιTruncLE b n hnb
  exact asIso (homologyMap ((K.truncGE a).ιTruncLE b) n) ≪≫
    (asIso (homologyMap (K.πTruncGE a) n)).symm

/-- **The lower-after-upper interval has the same original retained homology.**
For integer cochain `K` in abelian `C`, cuts `a,b`, and `a ≤ n ≤ b`, invert
the lower projection on the upper-cut source, then use the original upper inclusion:
\[
 e'_{K,n}^{a,b}:H^n(\tau_{\ge a}\tau_{\le b}K)\simeq H^n(K).
\]

Source: derived here from the two actual native quasi-isomorphisms at degree `n`. -/
noncomputable def smartCoIntervalNativeHomologyIso (K : CochainComplex C ℤ)
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b) :
    ((K.truncLE b).truncGE a).homology n ≅ K.homology n := by
  letI := (K.truncLE b).quasiIsoAt_πTruncGE a n han
  letI := K.quasiIsoAt_ιTruncLE b n hnb
  exact (asIso (homologyMap ((K.truncLE b).πTruncGE a) n)).symm ≪≫
    asIso (homologyMap (K.ιTruncLE b) n)

/-- **The retained interval homology Iso keeps the original lower projection.**
For integer `K` in abelian `C`, cuts `a,b` and `a ≤ n ≤ b`, the actual map
`e` to original homology has the original projection characteristic
\[
 e_{K,n}^{a,b}\,H^n(\pi_a^K)=H^n(\iota_b^{\tau_{\ge a}K}).
\]

Source: derived here by the inverse of the original native projection's homology map. -/
@[reassoc] lemma smartIntervalNativeHomologyIso_comp_π (K : CochainComplex C ℤ)
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b) :
    (smartIntervalNativeHomologyIso K a b n han hnb).hom ≫ homologyMap (K.πTruncGE a) n =
      homologyMap ((K.truncGE a).ιTruncLE b) n := by
  letI := K.quasiIsoAt_πTruncGE a n han
  dsimp [smartIntervalNativeHomologyIso]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- **The reverse-order retained homology Iso keeps the original upper inclusion.**
For integer `K` in abelian `C`, cuts `a,b` and `a ≤ n ≤ b`, its actual map
`e'` to original homology retains the upper inclusion equation
\[
 H^n(\pi_a^{\tau_{\le b}K})\,e'_{K,n}^{a,b}=H^n(\iota_b^K).
\]

Source: derived here by the inverse of the actual upper-cut source's lower projection map. -/
@[reassoc] lemma π_comp_smartCoIntervalNativeHomologyIso (K : CochainComplex C ℤ)
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b) :
    homologyMap ((K.truncLE b).πTruncGE a) n ≫
        (smartCoIntervalNativeHomologyIso K a b n han hnb).hom =
      homologyMap (K.ιTruncLE b) n := by
  letI := (K.truncLE b).quasiIsoAt_πTruncGE a n han
  dsimp [smartCoIntervalNativeHomologyIso]
  simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

/-- **The original interchange map has the actual retained homology characteristic.**
For integer `K` in abelian `C`, cuts `a,b` and `a ≤ n ≤ b`, let `z_K` be
the actual interchange map and `e,e'` the two original native homology Isos. Then
\[
 H^n(z_K^{a,b})\,e_{K,n}^{a,b}=e'_{K,n}^{a,b}.
\]

Source: derived here from the interchange's original projection/inclusion equation. -/
lemma smartTruncationInterchange_homology_characteristic (K : CochainComplex C ℤ)
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b) :
    homologyMap (smartTruncationInterchange K a b) n ≫
        (smartIntervalNativeHomologyIso K a b n han hnb).hom =
      (smartCoIntervalNativeHomologyIso K a b n han hnb).hom := by
  letI := (K.truncLE b).quasiIsoAt_πTruncGE a n han
  letI := K.quasiIsoAt_πTruncGE a n han
  apply (cancel_epi (homologyMap ((K.truncLE b).πTruncGE a) n)).1
  apply (cancel_mono (homologyMap (K.πTruncGE a) n)).1
  calc
    _ = homologyMap ((K.truncLE b).πTruncGE a) n ≫
        homologyMap (smartTruncationInterchange K a b) n ≫
          homologyMap ((K.truncGE a).ιTruncLE b) n := by
      rw [Category.assoc, Category.assoc, smartIntervalNativeHomologyIso_comp_π]
    _ = homologyMap (K.ιTruncLE b) n ≫ homologyMap (K.πTruncGE a) n := by
      have h := congrArg (fun f => homologyMap f n)
        (smartTruncationInterchange_characteristic K a b)
      simpa only [homologyMap_comp] using h
    _ = _ := by rw [π_comp_smartCoIntervalNativeHomologyIso]

/-- **The actual interchange homology map is invertible in every retained degree.**
For integer `K` in abelian `C`, arbitrary cuts `a,b`, and `a ≤ n ≤ b`, the
original interchange map has its actual homology map equal to `e' e⁻¹`, hence
\[
 H^n(z_K^{a,b})\text{ is invertible}.
\]

Source: derived here from the two actual native homology Isos and their characteristic equation. -/
lemma smartTruncationInterchange_homology_isIso (K : CochainComplex C ℤ)
    (a b n : ℤ) (han : a ≤ n) (hnb : n ≤ b) :
    IsIso (homologyMap (smartTruncationInterchange K a b) n) := by
  have h : homologyMap (smartTruncationInterchange K a b) n =
      (smartCoIntervalNativeHomologyIso K a b n han hnb).hom ≫
        (smartIntervalNativeHomologyIso K a b n han hnb).inv := by
    apply (cancel_mono (smartIntervalNativeHomologyIso K a b n han hnb).hom).1
    calc
      _ = (smartCoIntervalNativeHomologyIso K a b n han hnb).hom :=
        smartTruncationInterchange_homology_characteristic K a b n han hnb
      _ = _ := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h]
  infer_instance

/-- **The interval's actual homology is zero outside its two term cuts.**
For integer `K` in abelian `C`, arbitrary cuts `a,b` and integer degree `n`,
the actual term support of the upper-after-lower interval gives
\[
 n<a\ \text{or}\ b<n\Longrightarrow H^n(\tau_{\le b}\tau_{\ge a}K)=0.
\]

Source: derived here from native strict term support, monic cycles and epic homology projection. -/
lemma smartIntervalNativeHomology_isZero (K : CochainComplex C ℤ) (a b n : ℤ)
    (hn : n < a ∨ b < n) : IsZero (((K.truncGE a).truncLE b).homology n) := by
  have hX : IsZero (((K.truncGE a).truncLE b).X n) := by
    rcases hn with hn | hn
    · exact ((K.truncGE a).truncLE b).isZero_of_isStrictlyGE a n hn
    · exact ((K.truncGE a).truncLE b).isZero_of_isStrictlyLE b n hn
  exact IsZero.of_epi (((K.truncGE a).truncLE b).homologyπ n)
    (IsZero.of_mono (((K.truncGE a).truncLE b).iCycles n) hX)

/-- **The reverse-order interval has the same actual zero homology outside the cuts.**
For integer `K` in abelian `C`, arbitrary cuts `a,b` and integer `n`, actual
strict term support of the lower-after-upper interval gives
\[
 n<a\ \text{or}\ b<n\Longrightarrow H^n(\tau_{\ge a}\tau_{\le b}K)=0.
\]

Source: derived here from actual term support and native cycle/projection mono/epi properties. -/
lemma smartCoIntervalNativeHomology_isZero (K : CochainComplex C ℤ) (a b n : ℤ)
    (hn : n < a ∨ b < n) : IsZero (((K.truncLE b).truncGE a).homology n) := by
  have hX : IsZero (((K.truncLE b).truncGE a).X n) := by
    rcases hn with hn | hn
    · exact ((K.truncLE b).truncGE a).isZero_of_isStrictlyGE a n hn
    · exact ((K.truncLE b).truncGE a).isZero_of_isStrictlyLE b n hn
  exact IsZero.of_epi (((K.truncLE b).truncGE a).homologyπ n)
    (IsZero.of_mono (((K.truncLE b).truncGE a).iCycles n) hX)

end CochainComplex
