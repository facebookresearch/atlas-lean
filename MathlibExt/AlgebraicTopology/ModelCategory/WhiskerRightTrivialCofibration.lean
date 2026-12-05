/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.MonoidalUnitFromApproximant
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Right tensoring a trivial cofibration by a cofibrant object, without closedness

For `j : A ⟶ B` and an object `X`, the square

```
A ⊗ ⊥ --j ▷ ⊥--> B ⊗ ⊥
  |                 |
A ◁ (⊥ ⟶ X)        initial
  v                 v
A ⊗ X ----𝟙----> A ⊗ X
```

is a pushout as soon as `A ⊗ ⊥` and `B ⊗ ⊥` are initial (`initialCornerSquare`). Its
pushout-product corner `hP.desc (B ◁ (⊥ ⟶ X)) (j ▷ X) _` is exactly `j ▷ X`
(`initialCorner_eq`). Hence a supplied trivial pushout-product condition on the pair
`(j, ⊥ ⟶ X)`, stated against any pushout presentation, makes `j ▷ X` a trivial cofibration
(`whiskerRight_mem_trivialCofibrations_of_pushoutProduct`).

With the trivial pushout-product law for all trivial cofibrations and cofibrations
(`TrivialPushoutProductLaw`), and the initial tensor objects `Y ⊗ ⊥`, this gives the premise
`WhiskerRightTrivialCofibrationWeak` of the approximant unit witness
(`whiskerRightTrivialCofibrationWeak_of_pushoutProduct`). The initial tensor objects follow from
preservation of the empty colimit by left tensoring (`isInitial_tensor_initial`). No braiding or
closed structure is used.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe v u

open CategoryTheory Limits MonoidalCategory MorphismProperty

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Corner

variable {A B : C} (j : A ⟶ B) (X : C) [HasInitial C]

/-- The pushout square of `j ▷ ⊥` and `A ◁ (⊥ ⟶ X)` with identity right leg, from initiality of
`A ⊗ ⊥` and `B ⊗ ⊥`. -/
theorem initialCornerSquare (hA : IsInitial (A ⊗ ⊥_ C)) (hB : IsInitial (B ⊗ ⊥_ C)) :
    IsPushout (j ▷ ⊥_ C) (A ◁ initial.to X) (hB.to (A ⊗ X)) (𝟙 (A ⊗ X)) := by
  have : IsIso (j ▷ ⊥_ C) := ⟨⟨hB.to _, hA.hom_ext _ _, hB.hom_ext _ _⟩⟩
  exact IsPushout.of_horiz_isIso ⟨hA.hom_ext _ _⟩

/-- The pushout-product corner of `(j, ⊥ ⟶ X)` on any presentation whose right leg is the
identity of `A ⊗ X` is `j ▷ X`. -/
theorem initialCorner_eq {l : B ⊗ ⊥_ C ⟶ A ⊗ X}
    (hP : IsPushout (j ▷ ⊥_ C) (A ◁ initial.to X) l (𝟙 (A ⊗ X))) :
    hP.desc (B ◁ initial.to X) (j ▷ X) (whisker_exchange j (initial.to X)).symm = j ▷ X := by
  have h := hP.inr_desc (B ◁ initial.to X) (j ▷ X) (whisker_exchange j (initial.to X)).symm
  rwa [Category.id_comp] at h

end Corner

/-- The trivial pushout-product law: for a trivial cofibration `j` and a cofibration `i`, the
corner of every supplied pushout presentation of `(j ▷ _, _ ◁ i)` is a trivial cofibration. -/
def TrivialPushoutProductLaw [ModelCategory C] : Prop :=
  ∀ ⦃A B X Y P : C⦄ (j : A ⟶ B) (i : X ⟶ Y) {l : B ⊗ X ⟶ P} {r : A ⊗ Y ⟶ P}
    (hP : IsPushout (j ▷ X) (A ◁ i) l r), trivialCofibrations C j → cofibrations C i →
      trivialCofibrations C (hP.desc (B ◁ i) (j ▷ Y) (whisker_exchange j i).symm)

variable [ModelCategory C]

/-- **Closed-free tensoring of a trivial cofibration.** A supplied trivial pushout-product
condition on `(j, ⊥ ⟶ X)`, with `A ⊗ ⊥` and `B ⊗ ⊥` initial, makes `j ▷ X` a trivial
cofibration. -/
theorem whiskerRight_mem_trivialCofibrations_of_pushoutProduct {A B : C} (j : A ⟶ B) (X : C)
    (hA : IsInitial (A ⊗ ⊥_ C)) (hB : IsInitial (B ⊗ ⊥_ C))
    (hPP : ∀ {P : C} {l : B ⊗ ⊥_ C ⟶ P} {r : A ⊗ X ⟶ P}
      (hP : IsPushout (j ▷ ⊥_ C) (A ◁ initial.to X) l r),
      trivialCofibrations C (hP.desc (B ◁ initial.to X) (j ▷ X)
        (whisker_exchange j (initial.to X)).symm)) :
    trivialCofibrations C (j ▷ X) := by
  have h := hPP (initialCornerSquare j X hA hB)
  rwa [initialCorner_eq] at h

/-- The same from the law, for a trivial cofibration `j` and cofibrant `X`. -/
theorem whiskerRight_mem_trivialCofibrations_of_law (hLaw : TrivialPushoutProductLaw (C := C))
    (hInit : ∀ Y : C, IsInitial (Y ⊗ ⊥_ C)) {A B : C} (j : A ⟶ B)
    (hj : trivialCofibrations C j) (X : C) (hX : IsCofibrant X) :
    trivialCofibrations C (j ▷ X) :=
  whiskerRight_mem_trivialCofibrations_of_pushoutProduct j X (hInit A) (hInit B)
    (fun hP => hLaw j (initial.to X) hP hj ((cofibration_iff _).mp (by infer_instance)))

/-- The approximant premise from the trivial pushout-product law and the initial tensor
objects. -/
theorem whiskerRightTrivialCofibrationWeak_of_pushoutProduct
    (hLaw : TrivialPushoutProductLaw (C := C)) (hInit : ∀ Y : C, IsInitial (Y ⊗ ⊥_ C)) :
    WhiskerRightTrivialCofibrationWeak C :=
  fun X hX _ _ j _ hj => (whiskerRight_mem_trivialCofibrations_of_law hLaw hInit j hj X hX).2

/-- The initial tensor objects, from preservation of the empty colimit by left tensoring. -/
def isInitial_tensor_initial (Y : C) [PreservesColimit (Functor.empty.{0} C) (tensorLeft Y)] :
    IsInitial (Y ⊗ ⊥_ C) :=
  IsInitial.isInitialObj (tensorLeft Y) (⊥_ C) initialIsInitial

end HomotopicalAlgebra
