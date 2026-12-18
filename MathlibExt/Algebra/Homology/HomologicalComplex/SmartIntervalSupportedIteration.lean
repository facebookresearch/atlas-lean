/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalStrictSupport

/-!
# Supported interval iteration and the actual shift convention

If an integer cochain complex already has the literal two term bounds, its
two-cut complex is canonically isomorphic to it using the native inclusion and
projection. Every already-cut interval has these bounds. After shifting by `s`,
the bounds are `a-s` and `b-s`, following the native cochain shift convention.
The resulting iteration isomorphism is a genuine map of the shifted original
interval, not an assumed commutation theorem for unrestricted smart truncations.

Source: native strict-term support, native truncation inclusion/projection Isos,
and native strict-support shift transport; the two-cut iteration maps are derived here.
-/

@[expose] public section

universe v u

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **A supported native interval is canonically unchanged by its two cuts.**
For `K : CochainComplex C ℤ` in the abelian category `C`, assume its actual
terms vanish below `a` and above `b`. The actual native inclusion and projection
give the two-cut isomorphism, without preservation or exactness hypotheses:
\[
 e_K^{a,b}=\iota_b\pi_a^{-1}:
 \tau_{\le b}\tau_{\ge a}K\simeq K.
\]

Source: derived here from native strict-support truncation Isos and strict interval support. -/
noncomputable def smartIntervalSupportedIso (K : CochainComplex C ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] : (K.truncGE a).truncLE b ≅ K :=
  asIso ((K.truncGE a).ιTruncLE b) ≪≫ (asIso (K.πTruncGE a)).symm

/-- **The supported interval isomorphism retains the original lower projection.**
For integer `K` in abelian `C` with literal strict term bounds `a,b`, the
supported interval map satisfies its actual native characteristic equation:
\[
 e_K^{a,b}\,\pi_a=\iota_b.
\]

Source: derived here by cancellation of the earned native projection inverse. -/
@[reassoc] lemma smartIntervalSupportedIso_hom_comp_π (K : CochainComplex C ℤ)
    (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b] :
    (smartIntervalSupportedIso K a b).hom ≫ K.πTruncGE a =
      (K.truncGE a).ιTruncLE b := by
  dsimp [smartIntervalSupportedIso]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- **A native interval can be cut again at the same endpoints.**
For any integer cochain `K` in abelian `C`, put `W = τ≤b τ≥a K`. Its actual
terms already lie in the interval, so native iteration gives
\[
 \tau_{\le b}\tau_{\ge a}W\simeq W.
\]

Source: derived here by the supported interval Iso and both native term-support bounds. -/
noncomputable def smartIntervalIterationIso (K : CochainComplex C ℤ) (a b : ℤ) :
    (((K.truncGE a).truncLE b).truncGE a).truncLE b ≅ (K.truncGE a).truncLE b :=
  smartIntervalSupportedIso _ a b

/-- **Actual shifted interval iteration uses both translated cuts.**
For integer cochain `K` in abelian `C`, integer cuts `a,b`, and cochain shift
`s`, put `W = τ≤b τ≥a K`. The native shift convention gives literal term bounds
`a-s` and `b-s` on `W⟦s⟧`, and hence
\[
 \tau_{\le b-s}\tau_{\ge a-s}(W[s])\simeq W[s].
\]

Source: derived here from native strict-support shift transport and the supported interval Iso. -/
noncomputable def smartIntervalShiftIterationIso (K : CochainComplex C ℤ)
    (a b s : ℤ) :
    ((((K.truncGE a).truncLE b)⟦s⟧).truncGE (a - s)).truncLE (b - s) ≅
      ((K.truncGE a).truncLE b)⟦s⟧ := by
  let W := (K.truncGE a).truncLE b
  letI : (W⟦s⟧).IsStrictlyGE (a - s) := W.isStrictlyGE_shift a s (a - s) (by lia)
  letI : (W⟦s⟧).IsStrictlyLE (b - s) := W.isStrictlyLE_shift b s (b - s) (by lia)
  exact smartIntervalSupportedIso _ (a - s) (b - s)

end CochainComplex
