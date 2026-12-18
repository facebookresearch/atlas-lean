/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationCoefficientMorphisms

/-!
# Actual supported-complex coefficient comparison isomorphisms

When the original complex already has the actual strict term support of a smart
truncation, the native inclusion or projection is an isomorphism. Its coefficient
image is again strictly supported, and the canonical coefficient comparison is
therefore an actual complex isomorphism without extra exactness of the coefficient
functor. This supported case is distinct from the unbounded general term
comparison, whose endpoint isomorphy uses actual kernel or cokernel preservation.

Source: the native strict-support truncation criteria, mapped-complex support
preservation, and the actual characteristic equations of the coefficient maps.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Actual upper comparison on a strictly supported source.**
For the stated abelian categories and morphism universes, actual integer cochain
`K` with `K.IsStrictlyLE n`, and additive `F : C ⥤ D`, the native comparison is
\[
  \eta^+_{F,K}=F(\iota_{K,n})\,\iota_{FK,n}^{-1}.
\]
Both inverse morphisms are earned from actual strict term support.

Source: the characteristic upper inclusion equation and native inverse inclusion identity. -/
lemma upperSmartCoefficientMorphism_eq_of_strictlyLE (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ) [K.IsStrictlyLE n] :
    upperSmartCoefficientMorphism K F n =
      (F.mapHomologicalComplex (.up ℤ)).map (K.ιTruncLE n) ≫
        inv (((F.mapHomologicalComplex (.up ℤ)).obj K).ιTruncLE n) := by
  apply (cancel_mono (((F.mapHomologicalComplex (.up ℤ)).obj K).ιTruncLE n)).1
  rw [upperSmartCoefficientMorphism_comp_ι, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

/-- **Actual upper comparison is invertible on strict upper term support.**
For the same actual `K,F,n` and strict upper support, the complex map is
\[
  F(\tau_{\le n}K)\xrightarrow{\sim}\tau_{\le n}(FK).
\]
No flatness, kernel preservation, or global exactness assumption is added to `F`.

Source: native truncation isomorphisms of the actually supported complexes and
the proved comparison equation. -/
lemma isIso_upperSmartCoefficientMorphism_of_strictlyLE (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ) [K.IsStrictlyLE n] :
    IsIso (upperSmartCoefficientMorphism K F n) := by
  rw [upperSmartCoefficientMorphism_eq_of_strictlyLE]
  infer_instance

/-- **Actual lower comparison on a strictly supported source.**
For the same abelian categories, actual integer cochain `K` with
`K.IsStrictlyGE n`, and additive `F : C ⥤ D`, the canonical reverse comparison is
\[
  \eta^-_{F,K}=\pi_{FK,n}^{-1}\,F(\pi_{K,n}).
\]
The projections are invertible because the actual source and coefficient image
have the required strict lower term support.

Source: actual lower characteristic projection and native inverse projection identity. -/
lemma lowerSmartCoefficientMorphism_eq_of_strictlyGE (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ) [K.IsStrictlyGE n] :
    lowerSmartCoefficientMorphism K F n =
      inv (((F.mapHomologicalComplex (.up ℤ)).obj K).πTruncGE n) ≫
        (F.mapHomologicalComplex (.up ℤ)).map (K.πTruncGE n) := by
  apply (cancel_epi (((F.mapHomologicalComplex (.up ℤ)).obj K).πTruncGE n)).1
  rw [π_comp_lowerSmartCoefficientMorphism, ← Category.assoc,
    IsIso.hom_inv_id, Category.id_comp]

/-- **Actual lower comparison is invertible on strict lower term support.**
For the same actual `K,F,n` and strict lower term support,
\[
  \tau_{\ge n}(FK)\xrightarrow{\sim}F(\tau_{\ge n}K).
\]
This is a supported-complex conclusion and does not imply exactness of `F` on
arbitrary complexes or short exact sequences.

Source: the native actual support isomorphisms and proved reverse comparison equation. -/
lemma isIso_lowerSmartCoefficientMorphism_of_strictlyGE (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ) [K.IsStrictlyGE n] :
    IsIso (lowerSmartCoefficientMorphism K F n) := by
  rw [lowerSmartCoefficientMorphism_eq_of_strictlyGE]
  infer_instance

end CochainComplex
