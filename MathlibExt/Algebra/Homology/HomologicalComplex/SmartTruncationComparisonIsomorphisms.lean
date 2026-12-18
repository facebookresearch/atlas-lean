/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationEndpointIdentification

/-!
# Full native smart-truncation coefficient comparison isomorphisms

Away from the cut, the coefficient comparison is either a retained original-term
isomorphism or a morphism between two actual zero terms. At the cut, the component
is the actual native kernel/cokernel comparison identified previously. Thus
preservation of the one actual outgoing kernel gives an upper complex
isomorphism, and preservation of the one actual incoming cokernel gives the lower
complex isomorphism. No two-sided exactness hypothesis is introduced.

Source: native retained-term endpoint equations, actual strict support,
the endpoint component identifications, and `HomologicalComplex.isIso_of_components`.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Actual upper retained-term inclusion below the cut.**
For the stated abelian category `C`, actual integer cochain `K`, cut `n`, and
actual degree `i < n`,
\[
  (\iota_{K,n})_i=(K.truncLEXIso(n,i))\quad\text{as ordinary term morphisms}.
\]

Source: the native retained-term upper equation with the actual integer embedding index. -/
lemma ιTruncLE_f_eq_retained_of_lt (K : CochainComplex C ℤ) (n i : ℤ) (hi : i < n) :
    (K.ιTruncLE n).f i = (K.truncLEXIso n i hi).hom := by
  exact HomologicalComplex.ιTruncLE_f_eq_retainedChart K (embeddingUpIntLE n)
    (i := (n - i).natAbs)
    (by dsimp; rw [Int.natAbs_of_nonneg (by omega), sub_sub_cancel])
    (by intro h; rw [boundaryLE_embeddingUpIntLE_iff, Int.natAbs_eq_zero] at h; omega)

/-- **Actual lower retained-term projection above the cut.**
For the same abelian category, actual integer cochain `K`, cut `n`, and degree
`n < i`, the actual native projection satisfies
\[
  (\pi_{K,n})_i=(K.truncGEXIso(n,i))^{-1}.
\]

Source: the retained-term native lower equation and its actual term isomorphism. -/
lemma πTruncGE_f_eq_retained_inv_of_lt (K : CochainComplex C ℤ) (n i : ℤ) (hi : n < i) :
    (K.πTruncGE n).f i = (K.truncGEXIso n i hi).inv := by
  apply (cancel_mono (K.truncGEXIso n i hi).hom).1
  have h := HomologicalComplex.πTruncGE_f_comp_retainedChart K (embeddingUpIntGE n)
    (i := (i - n).natAbs)
    (by dsimp; rw [Int.natAbs_of_nonneg (by omega), add_sub_cancel])
    (by intro h; rw [boundaryGE_embeddingUpIntGE_iff, Int.natAbs_eq_zero] at h; omega)
  exact h.trans (K.truncGEXIso n i hi).inv_hom_id.symm

/-- **Upper coefficient comparison is invertible below its actual cut.**
For the stated abelian categories and morphism universes, actual integer cochain
`K`, additive `F`, cut `n`, and `i < n`,
\[
  (\eta^+_{F,K})_i\text{ is an isomorphism}.
\]
No preservation of an endpoint kernel is needed away from that endpoint.

Source: retained native term charts and the actual mapped-inclusion characteristic equation. -/
lemma isIso_upperSmartCoefficientMorphism_f_of_lt (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n i : ℤ) (hi : i < n) :
    IsIso ((upperSmartCoefficientMorphism K F n).f i) := by
  let T := (F.mapHomologicalComplex (.up ℤ)).obj K
  letI : IsIso ((T.ιTruncLE n).f i) := by rw [ιTruncLE_f_eq_retained_of_lt T n i hi]; infer_instance
  letI : IsIso (F.map ((K.ιTruncLE n).f i)) := by
    rw [ιTruncLE_f_eq_retained_of_lt K n i hi]
    infer_instance
  have h : (upperSmartCoefficientMorphism K F n).f i =
      F.map ((K.ιTruncLE n).f i) ≫ inv ((T.ιTruncLE n).f i) := by
    apply (cancel_mono ((T.ιTruncLE n).f i)).1
    have hc := congrArg (fun φ ↦ φ.f i) (upperSmartCoefficientMorphism_comp_ι K F n)
    rw [hc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [h]
  infer_instance

/-- **Lower coefficient comparison is invertible above its actual cut.**
For the same abelian categories, actual integer cochain `K`, additive `F`, cut
`n`, and `n < i`,
\[
  (\eta^-_{F,K})_i\text{ is an isomorphism}.
\]

Source: retained projection term isomorphisms and the actual mapped-projection equation. -/
lemma isIso_lowerSmartCoefficientMorphism_f_of_lt (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n i : ℤ) (hi : n < i) :
    IsIso ((lowerSmartCoefficientMorphism K F n).f i) := by
  let T := (F.mapHomologicalComplex (.up ℤ)).obj K
  letI : IsIso ((T.πTruncGE n).f i) := by
    rw [πTruncGE_f_eq_retained_inv_of_lt T n i hi]
    infer_instance
  letI : IsIso (F.map ((K.πTruncGE n).f i)) := by
    rw [πTruncGE_f_eq_retained_inv_of_lt K n i hi]
    infer_instance
  have h : (lowerSmartCoefficientMorphism K F n).f i =
      inv ((T.πTruncGE n).f i) ≫ F.map ((K.πTruncGE n).f i) := by
    apply (cancel_epi ((T.πTruncGE n).f i)).1
    have hc := congrArg (fun φ ↦ φ.f i) (π_comp_lowerSmartCoefficientMorphism K F n)
    rw [hc, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  rw [h]
  infer_instance

/-- **The actual outgoing kernel alone makes the full upper comparison invertible.**
For the stated abelian categories, actual integer cochain `K`, additive `F`, and
cut `n`, assume only preservation of the native kernel diagram of `(K.sc n).g`.
Then the actual constructed complex morphism is
\[
  F(\tau_{\le n}K)\xrightarrow{\sim}\tau_{\le n}(FK).
\]
No cokernel-preservation or global exactness assumption is added.

Source: retained/zero terms, the actual native kernel-comparison endpoint, and
native componentwise complex isomorphy. -/
lemma isIso_upperSmartCoefficientMorphism (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ)
    [PreservesLimit (parallelPair (K.sc n).g 0) F] :
    IsIso (upperSmartCoefficientMorphism K F n) := by
  haveI (i : ℤ) : IsIso ((upperSmartCoefficientMorphism K F n).f i) := by
    rcases lt_trichotomy i n with hi | hi | hi
    · exact isIso_upperSmartCoefficientMorphism_f_of_lt K F n i hi
    · subst i
      rw [upperSmartCoefficientMorphism_f_endpoint]
      exact isIso_upperSmartTermCoefficientMap K F n
    · exact
        (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncLE n)).isZero_of_isStrictlyLE n i hi).isIso
        ((((F.mapHomologicalComplex (.up ℤ)).obj K).truncLE n).isZero_of_isStrictlyLE n i hi) _
  exact HomologicalComplex.isIso_of_components _

/-- **The actual incoming cokernel alone makes the full lower comparison invertible.**
For the same categories, actual integer cochain `K`, additive `F`, and cut `n`,
assume only preservation of the native cokernel diagram of `(K.sc n).f`.
Then the actual reverse comparison is
\[
  \tau_{\ge n}(FK)\xrightarrow{\sim}F(\tau_{\ge n}K).
\]
No kernel preservation or flatness of a tensor coefficient is needed.

Source: actual retained/zero components, the actual cokernel-comparison endpoint,
and native `HomologicalComplex.isIso_of_components`. -/
lemma isIso_lowerSmartCoefficientMorphism (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ)
    [PreservesColimit (parallelPair (K.sc n).f 0) F] :
    IsIso (lowerSmartCoefficientMorphism K F n) := by
  haveI (i : ℤ) : IsIso ((lowerSmartCoefficientMorphism K F n).f i) := by
    rcases lt_trichotomy i n with hi | hi | hi
    · exact
        ((((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE n).isZero_of_isStrictlyGE n i hi).isIso
        (((F.mapHomologicalComplex (.up ℤ)).obj (K.truncGE n)).isZero_of_isStrictlyGE n i hi) _
    · subst i
      rw [lowerSmartCoefficientMorphism_f_endpoint]
      exact isIso_lowerSmartTermCoefficientMap K F n
    · exact isIso_lowerSmartCoefficientMorphism_f_of_lt K F n i hi
  exact HomologicalComplex.isIso_of_components _

end CochainComplex
