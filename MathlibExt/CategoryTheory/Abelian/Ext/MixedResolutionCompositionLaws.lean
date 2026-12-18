/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionComposition
public import MathlibExt.CategoryTheory.Abelian.Ext.MixedResolutionDegreeZero

/-!
# Native units and associativity of actual mixed-resolution products

The actual degree-zero augmentation cocycle of the identity is a unit
for mixed composition. Three original mixed classes compose associatively.
The mixed reader is injective, so its native Yoneda product law and the
existing Ext unit/associativity laws prove these cohomology identities.

Only the supplied projective/injective models and explicit HasExt are
used. Neither an output isomorphism nor a new graded ring foundation
is assumed or constructed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z W : C}

/-- The original identity augmentation class is a right unit in the supplied target model. -/
theorem mixedCohomologyComp_map_id_right (P : ProjectiveResolution X)
    (I : InjectiveResolution Y) (Q : ProjectiveResolution Y) (n : ℕ)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    mixedCohomologyComp P I Q I n 0 n (add_zero n) z (mixedMapClass Q I (𝟙 Y)) = z := by
  apply mixedExtClass_injective P I n
  rw [mixedCohomologyComp_ext_read, mixedMapClass_ext_read, Ext.comp_mk₀_id]

/-- The original identity augmentation class is a left unit in the supplied source model. -/
theorem mixedCohomologyComp_map_id_left (P : ProjectiveResolution X)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ)
    (z : CohomologyClass P.cochainComplex J.cochainComplex (n : ℤ)) :
    mixedCohomologyComp P I P J 0 n n (zero_add n) (mixedMapClass P I (𝟙 X)) z = z := by
  apply mixedExtClass_injective P J n
  rw [mixedCohomologyComp_ext_read, mixedMapClass_ext_read, Ext.mk₀_id_comp]

/-- Three original mixed classes satisfy native graded associativity in the supplied models. -/
theorem mixedCohomologyComp_assoc (P : ProjectiveResolution X) (I : InjectiveResolution Y)
    (Q : ProjectiveResolution Y) (J : InjectiveResolution Z)
    (T : ProjectiveResolution Z) (K : InjectiveResolution W)
    (a b c ab bc p : ℕ) (hab : a + b = ab) (hbc : b + c = bc) (h : a + b + c = p)
    (x : CohomologyClass P.cochainComplex I.cochainComplex (a : ℤ))
    (y : CohomologyClass Q.cochainComplex J.cochainComplex (b : ℤ))
    (z : CohomologyClass T.cochainComplex K.cochainComplex (c : ℤ)) :
    mixedCohomologyComp P J T K ab c p (by lia)
      (mixedCohomologyComp P I Q J a b ab hab x y) z =
    mixedCohomologyComp P I Q K a bc p (by lia) x
      (mixedCohomologyComp Q J T K b c bc hbc y z) := by
  apply mixedExtClass_injective P K p
  rw [mixedCohomologyComp_ext_read, mixedCohomologyComp_ext_read,
    mixedCohomologyComp_ext_read, mixedCohomologyComp_ext_read]
  exact Ext.comp_assoc (mixedExtClass P I a x) (mixedExtClass Q J b y)
    (mixedExtClass T K c z) hab hbc h

end CategoryTheory.ProjectiveResolution
