/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOneAdditive
public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Original Roos maps under split retracts of inverse sequences

A retract of whole inverse sequences gives a retract of their original
identity-minus-shift arrows, using the original product maps in both degrees.
The existing functors transport the same split equations to the Roos
cokernels and chosen limits. Cokernel vanishing and epimorphy descend through
these actual retracts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

section Products

variable [Preadditive C] [HasCountableProducts C] {A B : ℕᵒᵖ ⥤ C}

/-- The original product maps retain the supplied whole-sequence split equation. -/
theorem sequentialProductMap_retract (R : Retract A B) :
    sequentialProductMap R.i ≫ sequentialProductMap R.r = 𝟙 (sequentialProduct A) := by
  rw [sequentialProductMap_comp, R.retract, sequentialProductMap_id]

/-- The supplied sequence retract gives the actual retract of the original difference arrows. -/
def sequentialDifferenceRetractArrow (R : Retract A B) :
    RetractArrow (sequentialDifference A) (sequentialDifference B) where
  i := Arrow.homMk (sequentialProductMap R.i) (sequentialProductMap R.i)
    (sequentialDifference_naturality R.i)
  r := Arrow.homMk (sequentialProductMap R.r) (sequentialProductMap R.r)
    (sequentialDifference_naturality R.r)
  retract := by
    ext <;> exact sequentialProductMap_retract R

/-- Native stability under retracts preserves epimorphy of the original difference map. -/
theorem sequentialDifference_epi_of_retract (R : Retract A B)
    [Epi (sequentialDifference B)] : Epi (sequentialDifference A) :=
  MorphismProperty.of_retract (P := MorphismProperty.epimorphisms C)
    (sequentialDifferenceRetractArrow R) inferInstance

variable [HasCokernels C]

/-- The existing Roos cokernel functor transports the same split equation. -/
theorem sequentialLimOneMap_retract (R : Retract A B) :
    sequentialLimOneMap R.i ≫ sequentialLimOneMap R.r = 𝟙 (sequentialLimOne A) :=
  (R.map (sequentialLimOneFunctor (C := C))).retract

/-- The original cokernel quotient retains the actual retract inclusion. -/
@[reassoc]
theorem sequentialLimOne_retract_π (R : Retract A B) :
    sequentialLimOneπ A ≫ (R.map (sequentialLimOneFunctor (C := C))).i =
      sequentialProductMap R.i ≫ sequentialLimOneπ B :=
  sequentialLimOneπ_comp_map R.i

/-- A split retract of a zero Roos cokernel is zero through the actual functor maps. -/
theorem sequentialLimOne_isZero_of_retract (R : Retract A B)
    (hB : IsZero (sequentialLimOne B)) : IsZero (sequentialLimOne A) := by
  let r := R.map (sequentialLimOneFunctor (C := C))
  apply (IsZero.iff_id_eq_zero _).2
  calc
    𝟙 (sequentialLimOne A) = r.i ≫ r.r := r.retract.symm
    _ = 0 := by rw [hB.eq_of_tgt r.i 0, zero_comp]

end Products

section Limits

variable [HasLimitsOfShape ℕᵒᵖ C] {A B A' B' : ℕᵒᵖ ⥤ C}

/-- The chosen-limit functor retains the supplied whole-sequence split equation. -/
theorem limMap_retract (R : Retract A B) :
    limMap R.i ≫ limMap R.r = 𝟙 (limit A) :=
  (R.map (lim (J := ℕᵒᵖ) (C := C))).retract

/-- Epimorphy on chosen limits descends through an actual retract of sequence morphisms. -/
theorem limMap_epi_of_retract {f : A ⟶ B} {g : A' ⟶ B'} (R : RetractArrow f g)
    [Epi (limMap g)] : Epi (limMap f) :=
  MorphismProperty.of_retract (P := MorphismProperty.epimorphisms C)
    (R.map (lim (J := ℕᵒᵖ) (C := C))) inferInstance

end Limits

end CategoryTheory.Limits
