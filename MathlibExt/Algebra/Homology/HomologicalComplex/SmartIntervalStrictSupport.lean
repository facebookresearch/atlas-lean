/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Actual strict support of two native smart cuts

For an abelian category `C`, the native upper inclusion is monic in every degree
and the native lower projection is epic in every degree. Consequently an upper
cut preserves an existing strict lower bound, and a lower cut preserves an
existing strict upper bound. Both orders of the two cuts are supported on their
literal integer interval. These are statements about terms, not only homology.

Source: native smart truncation inclusions/projections and zero-object transport
along monomorphisms and epimorphisms; the interval consequences are derived here.
-/

@[expose] public section

universe v u

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **An upper cut preserves a strict lower term bound.**
For `K : CochainComplex C ℤ` in the abelian category `C`, if `K.X i = 0` for
`i < a`, then `(K.truncLE b).X i = 0` for the same degrees:
\[
 K\in C^{\ge a}_{\mathrm{term}}\Longrightarrow
 \tau_{\le b}K\in C^{\ge a}_{\mathrm{term}}.
\]

Source: derived here from the native monic upper inclusion in each degree. -/
instance smartInterval_truncLE_strictlyGE (K : CochainComplex C ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] : (K.truncLE b).IsStrictlyGE a := by
  rw [isStrictlyGE_iff]
  intro i hi
  exact IsZero.of_mono ((K.ιTruncLE b).f i) (K.isZero_of_isStrictlyGE a i hi)

/-- **A lower cut preserves a strict upper term bound.**
For `K : CochainComplex C ℤ` in the abelian category `C`, if `K.X i = 0` for
`b < i`, then `(K.truncGE a).X i = 0` for those degrees:
\[
 K\in C^{\le b}_{\mathrm{term}}\Longrightarrow
 \tau_{\ge a}K\in C^{\le b}_{\mathrm{term}}.
\]

Source: derived here from the native epic lower projection in each degree. -/
instance smartInterval_truncGE_strictlyLE (K : CochainComplex C ℤ) (a b : ℤ)
    [K.IsStrictlyLE b] : (K.truncGE a).IsStrictlyLE b := by
  rw [isStrictlyLE_iff]
  intro i hi
  exact IsZero.of_epi ((K.πTruncGE a).f i) (K.isZero_of_isStrictlyLE b i hi)

/-- **An empty strict interval gives a zero complex.**
For `K : CochainComplex C ℤ` in the abelian category `C`, assume its actual
terms vanish below `a` and above `b`. If `b < a`, every term is zero, hence
\[
 b<a,\quad K\in C^{\ge a}_{\mathrm{term}}\cap C^{\le b}_{\mathrm{term}}
 \Longrightarrow K\simeq 0.
\]

Source: derived here from the two native strict-term bounds and complex extensionality. -/
lemma smartInterval_isZero_of_empty (K : CochainComplex C ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] (hba : b < a) : IsZero K := by
  apply (IsZero.iff_id_eq_zero K).2
  ext i
  by_cases hi : i < a
  · exact (K.isZero_of_isStrictlyGE a i hi).eq_of_src _ _
  · exact (K.isZero_of_isStrictlyLE b i (by lia)).eq_of_src _ _

/-- **The upper-after-lower interval is zero for reversed cuts.**
For `K : CochainComplex C ℤ` in the abelian category `C`, the actual two-cut
complex vanishes when the upper integer endpoint is below the lower endpoint:
\[
 b<a\Longrightarrow \tau_{\le b}\tau_{\ge a}K\simeq 0.
\]

Source: derived here from the native support of each cut and the empty-interval lemma. -/
lemma smartInterval_upperLower_isZero (K : CochainComplex C ℤ) (a b : ℤ)
    (hba : b < a) : IsZero ((K.truncGE a).truncLE b) :=
  smartInterval_isZero_of_empty _ a b hba

/-- **The lower-after-upper interval is zero for reversed cuts.**
For `K : CochainComplex C ℤ` in the abelian category `C`, the other actual
two-cut complex also vanishes for the same literal empty interval:
\[
 b<a\Longrightarrow \tau_{\ge a}\tau_{\le b}K\simeq 0.
\]

Source: derived here from native strict support and the empty-interval lemma. -/
lemma smartInterval_lowerUpper_isZero (K : CochainComplex C ℤ) (a b : ℤ)
    (hba : b < a) : IsZero ((K.truncLE b).truncGE a) :=
  smartInterval_isZero_of_empty _ a b hba

end CochainComplex
