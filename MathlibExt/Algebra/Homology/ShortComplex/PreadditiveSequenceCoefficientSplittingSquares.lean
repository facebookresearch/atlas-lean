/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreadditiveSequenceNaturalSplitting

/-!
# Actual coefficient naturality of coherent splitting maps in general categories

For E,F:C→D additive and an actual coefficient natural transformation τ:E→F,
native ShortComplex.mapNatTrans maps each original sequence. Its components
commute with the actual mapped original retraction and section by τ naturality.
This retains arbitrary preadditive coefficient categories, actual source worlds,
and original diagrammatic map order without an expected splitting outcome.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.PreadditiveSequenceNaturalSplitting

universe uI vI uC vC uD vD

variable {I : Type uI} [Category.{vI} I]
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {L : I ⥤ ShortComplex C} (σ : PreadditiveSequenceNaturalSplitting L)
  (E F : C ⥤ D) [E.Additive] [F.Additive] (τ : E ⟶ F)

/-- **Actual coefficient naturality intertwines the original mapped coherent retractions.**
For X∈I, native mapNatTrans(τ) has component τ(L(X).X₂). Naturality
on the actual original σ.r(X) states that E(r);τ₁=τ₂;F(r). This
is the retraction square of the mapped coherent data, requiring no coefficient
kernel preservation, exactness, faithfulness or expected splitting comparison map.

Source: derived here.
-/
theorem mapCoefficient_retraction_square (X : I) :
    ((L.obj X).mapNatTrans τ).τ₂ ≫ (σ.mapCoefficient F).r X =
      (σ.mapCoefficient E).r X ≫ ((L.obj X).mapNatTrans τ).τ₁ :=
  (τ.naturality (σ.r X)).symm

/-- **Actual coefficient naturality intertwines the original mapped coherent sections.**
For X, native mapNatTrans(τ) has component τ(L(X).X₃). Naturality
on the actual original σ.s(X) gives E(s);τ₂=τ₃;F(s). Thus the
section square commutes in the general preadditive category D, without assuming
τ is an isomorphism or E,F preserve arbitrary kernels.

Source: derived here.
-/
theorem mapCoefficient_section_square (X : I) :
    ((L.obj X).mapNatTrans τ).τ₃ ≫ (σ.mapCoefficient F).s X =
      (σ.mapCoefficient E).s X ≫ ((L.obj X).mapNatTrans τ).τ₂ :=
  (τ.naturality (σ.s X)).symm

end CategoryTheory.ShortComplex.PreadditiveSequenceNaturalSplitting
