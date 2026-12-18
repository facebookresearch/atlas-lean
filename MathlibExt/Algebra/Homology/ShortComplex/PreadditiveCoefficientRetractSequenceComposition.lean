/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreadditiveSequenceCoefficientRetractSplitting

/-!
# Actual iterated coefficient-functor retract descent of coherent sequence maps

For original natural retracts E→F→G with their actual reverse maps, the
composite E→G is an actual retract. Descending original coherent G-splitting
maps through two steps or through the composite gives the same original
retraction and section maps by category associativity. This is an actual
coefficient coherence theorem for sequences, not a second compression factory
or assumed target splitting/identity outcome.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uI vI uC vC uD vD

variable {I : Type uI} [Category.{vI} I]
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (L : I ⥤ ShortComplex C) (E F G : C ⥤ D)
  [E.Additive] [F.Additive] [G.Additive]
  (i : E ⟶ F) (r : F ⟶ E) (hir : i ≫ r = 𝟙 E)
  (j : F ⟶ G) (s : G ⟶ F) (hjs : j ≫ s = 𝟙 F)
  (σ : PreadditiveSequenceNaturalSplitting (L ⋙ G.mapShortComplex))

include hir hjs in

/-- **Two actual coefficient-functor retracts compose to an actual original retract.**
For E→F→G, forward i;j and reverse s;r satisfy (i;j);(s;r)=id_E.
Use only the actual original j;s=id_F and i;r=id_E equations with
native associativity, not an expected compression, splitting or kernel outcome.

Source: derived here.
-/
theorem coefficientRetractSequence_composite_id :
    (i ≫ j) ≫ (s ≫ r) = 𝟙 E := by
  rw [Category.assoc, ← Category.assoc j s r, hjs, Category.id_comp, hir]

/-- **Iterated actual retraction-map descent agrees with the original composite descent.**
For X, the two-step retraction is i₂;j₂;σ.r;s₁;r₁. The composite
E→G retract gives the same original map with different parentheses. Native
associativity proves equality, retaining the actual coefficient maps and sequence
endpoints without any desired splitting or source-coherence result premise.

Source: derived here.
-/
theorem coefficientRetractSequenceR_comp (X : I) :
    coefficientRetractSequenceR L E F i r
      (coefficientRetractSequenceSplitting L F G j s hjs σ) X =
      coefficientRetractSequenceR L E G (i ≫ j) (s ≫ r) σ X := by
  simp only [coefficientRetractSequenceR, coefficientRetractSequenceSplitting,
    NatTrans.comp_app, Category.assoc]

/-- **Iterated actual section-map descent agrees with the original composite descent.**
For X, the two-step section is i₃;j₃;σ.s;s₂;r₂. It equals the section
for the actual composite natural retract by category associativity. The original
sequence and forward/reverse coefficient maps are preserved, with no assumed
quotient model, target exactness or native boundary outcome.

Source: derived here.
-/
theorem coefficientRetractSequenceS_comp (X : I) :
    coefficientRetractSequenceS L E F i r
      (coefficientRetractSequenceSplitting L F G j s hjs σ) X =
      coefficientRetractSequenceS L E G (i ≫ j) (s ≫ r) σ X := by
  simp only [coefficientRetractSequenceS, coefficientRetractSequenceSplitting,
    NatTrans.comp_app, Category.assoc]

end CategoryTheory.ShortComplex
