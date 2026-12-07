/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Duality.Op.MapId
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Coherence

/-!
# Actual structural PF and comparison bindings for the finite source/Op adapter

Existing fixed-section/swap equalities compare complete pre/postcomposition
pseudofunctors. Existing whisker-compositor identities then give the full
actual compositor Isos. The swap PF's real mapId/map₂Iso values are retained;
no guessed category dictionary or new source type is used.
-/

@[expose] public section

namespace CategoryTheory.TricategoryStruct

open Category Bicategory Pseudofunctor

universe x w v u

private theorem mapComp_heq_of_pf_eq
    {A : Type*} [Bicategory A] {C : Type*} [Bicategory C]
    {P Q : A ⥤ᵖ C} (h : P = Q) {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    HEq (P.mapComp f g) (Q.mapComp f g) := by
  subst h
  rfl

variable {T : Type u} [S : TricategoryStruct.{x, w, v, u} T]
variable {a b c : T}

/-- Complete Op precomposition is the actual source postcomposition PF. -/
theorem preComp_op (a : T) (h : b ⟶ c) :
    @TricategoryStruct.preComp (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) h (TriDual.Op.of a) =
      @TricategoryStruct.postComp T S a b c h := by
  let C := @TricategoryStruct.comp' T S a b c
  let swapPf := (Bicategory.Prod.swap (b ⟶ c) (a ⟶
    b)).toStrictlyUnitaryPseudofunctor.toPseudofunctor
  change (Bicategory.Prod.sectR h (a ⟶ b)).toPseudofunctor.comp (swapPf.comp C) =
    (Bicategory.Prod.sectL (a ⟶ b) h).toPseudofunctor.comp C
  rw [← Pseudofunctor.comp_assoc, Pseudofunctor.sectR_comp_swap]

/-- Complete Op postcomposition is the actual source precomposition PF. -/
theorem postComp_op (f : a ⟶ b) (c : T) :
    @TricategoryStruct.postComp (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) (TriDual.Op.of a) f =
      @TricategoryStruct.preComp T S a b f c := by
  let C := @TricategoryStruct.comp' T S a b c
  let swapPf := (Bicategory.Prod.swap (b ⟶ c) (a ⟶
    b)).toStrictlyUnitaryPseudofunctor.toPseudofunctor
  change (Bicategory.Prod.sectL (b ⟶ c) f).toPseudofunctor.comp (swapPf.comp C) =
    (Bicategory.Prod.sectR f (b ⟶ c)).toPseudofunctor.comp C
  rw [← Pseudofunctor.comp_assoc, Pseudofunctor.sectL_comp_swap]

/-- The actual Op composition identity comparison is the source comparison at swapped factors. -/
theorem mapId_op (f : a ⟶ b) (g : b ⟶ c) :
    (@TricategoryStruct.comp' (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) (TriDual.Op.of a)).mapId (g, f) =
      (@TricategoryStruct.comp' T S a b c).mapId (f, g) := by
  apply Iso.ext
  change (@TricategoryStruct.comp' T S a b c).map₂ (𝟙 (𝟙 (f, g))) ≫
      ((@TricategoryStruct.comp' T S a b c).mapId (f, g)).hom =
    ((@TricategoryStruct.comp' T S a b c).mapId (f, g)).hom
  rw [PrelaxFunctor.map₂_id, Category.id_comp]

/-- The actual Op left compositor is the source right compositor, including its fixed-section
  caps. -/
theorem whiskerLeftComp_op {p q r : a ⟶ b} (eta : p ⟶ q) (theta : q ⟶ r) (h : b ⟶ c) :
    @TricategoryStruct.whiskerLeftComp (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) (TriDual.Op.of a) h p q r eta theta =
      @TricategoryStruct.whiskerRightComp T S a b c p q r eta theta h := by
  rw [whiskerLeftComp_eq, whiskerRightComp_eq]
  exact eq_of_heq
    (mapComp_heq_of_pf_eq (@TricategoryStruct.preComp_op T S b c a h) eta theta)

/-- The actual Op right compositor is the source left compositor with every comparison retained. -/
theorem whiskerRightComp_op (f : a ⟶ b) {p q r : b ⟶ c} (eta : p ⟶ q) (theta : q ⟶ r) :
    @TricategoryStruct.whiskerRightComp (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) (TriDual.Op.of a) p q r eta theta f =
      @TricategoryStruct.whiskerLeftComp T S a b c f p q r eta theta := by
  rw [whiskerRightComp_eq, whiskerLeftComp_eq]
  exact eq_of_heq
    (mapComp_heq_of_pf_eq (@TricategoryStruct.postComp_op T S a b f c) eta theta)

/-- Op left-whiskering's actual identity comparison is the source right-whiskering comparison. -/
theorem whiskerLeftId_op (f : a ⟶ b) (g : b ⟶ c) :
    @TricategoryStruct.whiskerLeftId (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) (TriDual.Op.of a) g f =
      @TricategoryStruct.whiskerRightId T S a b c f g := mapId_op f g

/-- Op right-whiskering's actual identity comparison is the source left-whiskering comparison. -/
theorem whiskerRightId_op (f : a ⟶ b) (g : b ⟶ c) :
    @TricategoryStruct.whiskerRightId (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) (TriDual.Op.of a) g f =
      @TricategoryStruct.whiskerLeftId T S a b c f g := mapId_op f g

end CategoryTheory.TricategoryStruct
