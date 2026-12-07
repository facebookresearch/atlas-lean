/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

import MathlibExt.CategoryTheory.Monoidal.NonsymmetricBraidedWitness

/-!
# Concrete nonsymmetric braided witness clients

Direct public-API checks for the integer-bicharacter braided category:
object tensor values and unit, morphism labels under composition and whiskering,
two distinct endomorphisms of `Bichar.mk 1`, morphism `Nontrivial` and
not-`Subsingleton` evidence, skeletal equalities recovered from a morphism and
from an iso, braiding labels at explicit objects, the named double-braiding
theorem at `1, 1`, and an independent direct failure of symmetry at `1, 2`.
No new category instance is installed and no implementation argument is
re-proved here.

Nonclaims: no delooping, no terminal obstruction, and no symmetry claim here.
-/

namespace MathlibExtTest.NonsymmetricBraidedWitnessTest

open CategoryTheory MonoidalCategory
open CategoryTheory.NonsymmetricBraidedWitness

section TensorObjects

-- Object tensor computation at explicit objects.
example : (Bichar.mk 1 ⊗ Bichar.mk 2).val = 3 := by decide

-- Object tensor computation on the diagonal.
example : (Bichar.mk 1 ⊗ Bichar.mk 1).val = 2 := by decide

-- Tensor unit value.
example : (𝟙_ Bichar).val = 0 := rfl

end TensorObjects

section Labels

-- Identity carries label zero.
example : label (𝟙 (Bichar.mk 1)) = 0 := label_id _

-- Explicit morphism label projection.
example : label ((PLift.up rfl, 5) : Bichar.mk 1 ⟶ Bichar.mk 1) = 5 := rfl

-- Composition adds labels.
example (f : Bichar.mk 1 ⟶ Bichar.mk 1) (g : Bichar.mk 1 ⟶ Bichar.mk 1) :
    label (f ≫ g) = label f + label g :=
  label_comp f g

-- Left whiskering preserves the label.
example (f : Bichar.mk 2 ⟶ Bichar.mk 2) :
    (Bichar.mk 1 ◁ f).2 = f.2 :=
  whiskerLeft_snd _ f

-- Right whiskering preserves the label.
example (f : Bichar.mk 1 ⟶ Bichar.mk 1) :
    (f ▷ Bichar.mk 2).2 = f.2 :=
  whiskerRight_snd f _

end Labels

section DistinctEndomorphisms

-- First explicit endomorphism differs from the second by its label.
example : ((PLift.up rfl, 0) : Bichar.mk 1 ⟶ Bichar.mk 1) ≠ (PLift.up rfl, 1) := by
  intro h
  have hcongr := congrArg label h
  change (0 : ℤ) = 1 at hcongr
  have hne : (0 : ℤ) ≠ 1 := by decide
  exact hne hcongr

-- The identity endomorphism differs from the label-one endomorphism.
example : 𝟙 (Bichar.mk 1) ≠ ((PLift.up rfl, 1) : Bichar.mk 1 ⟶ Bichar.mk 1) := by
  intro h
  have hcongr := congrArg label h
  simp only [label_id] at hcongr
  change (0 : ℤ) = 1 at hcongr
  have hne : (0 : ℤ) ≠ 1 := by decide
  exact hne hcongr

end DistinctEndomorphisms

section MorphismSize

-- Endomorphisms of `Bichar.mk 1` are nontrivial.
example : Nontrivial (Bichar.mk 1 ⟶ Bichar.mk 1) :=
  hom_nontrivial

-- Endomorphisms of `Bichar.mk 1` do not collapse.
example : ¬ Subsingleton (Bichar.mk 1 ⟶ Bichar.mk 1) :=
  hom_not_subsingleton

end MorphismSize

section Skeletal

-- A morphism recovers equality of underlying integers.
example {X Y : Bichar} (f : X ⟶ Y) : X.val = Y.val :=
  skeletalEq f

-- An iso recovers equality of objects.
example {X Y : Bichar} (e : X ≅ Y) : X = Y :=
  skeletal_obj_eq_of_iso e

-- Concrete associator iso recovers the object equality.
example : (Bichar.mk 1 ⊗ Bichar.mk 2) ⊗ Bichar.mk 3 =
    Bichar.mk 1 ⊗ (Bichar.mk 2 ⊗ Bichar.mk 3) :=
  skeletal_obj_eq_of_iso (α_ (Bichar.mk 1) (Bichar.mk 2) (Bichar.mk 3))

-- Concrete braiding morphism recovers the skeletal value equality.
example : (Bichar.mk 1 ⊗ Bichar.mk 2).val = (Bichar.mk 2 ⊗ Bichar.mk 1).val :=
  skeletalEq (β_ (Bichar.mk 1) (Bichar.mk 2)).hom

end Skeletal

section BraidingLabels

-- Braiding label at explicit objects through the public simp lemma.
example : label (β_ (Bichar.mk 1) (Bichar.mk 2)).hom = 1 * 2 :=
  label_braiding _ _

-- Braiding label value at `1, 2`.
example : label (β_ (Bichar.mk 1) (Bichar.mk 2)).hom = 2 := by decide

-- Braiding label value at `2, 3`.
example : label (β_ (Bichar.mk 2) (Bichar.mk 3)).hom = 6 := by decide

end BraidingLabels

section DoubleBraiding

-- Client of the named nonsymmetry theorem at `1, 1`.
example : (β_ (Bichar.mk 1) (Bichar.mk 1)).hom ≫
    (β_ (Bichar.mk 1) (Bichar.mk 1)).hom ≠
    𝟙 (Bichar.mk 1 ⊗ Bichar.mk 1) :=
  doubleBraiding_one_one_ne_id

-- Independent direct failure of symmetry at the concrete pair `1, 2`.
example : (β_ (Bichar.mk 1) (Bichar.mk 2)).hom ≫
    (β_ (Bichar.mk 2) (Bichar.mk 1)).hom ≠
    𝟙 (Bichar.mk 1 ⊗ Bichar.mk 2) := by
  intro h
  have hcongr := congrArg label h
  simp only [label_comp, label_braiding, label_id] at hcongr
  have hne : (1 : ℤ) * 2 + 2 * 1 ≠ 0 := by decide
  exact hne hcongr

end DoubleBraiding

end MathlibExtTest.NonsymmetricBraidedWitnessTest
