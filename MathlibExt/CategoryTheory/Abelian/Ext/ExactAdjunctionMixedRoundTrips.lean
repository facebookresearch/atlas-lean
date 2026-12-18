/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactAdjunctionMixedPair

/-!
# Original round trips and choice coherence of paired mixed adjunction maps

The original unit-side and counit-side class maps are inverse on the
given supplied models. The existing native adjunction Ext equivalence
and its inverse prove these identities through the injective mixed
reader. The chosen chain maps themselves need not compose to identities.

Both additive map compositions are identities, and different actual
comparison choices retain the same class map. No new equivalence object,
output-Iso premise or global resolved-object preservation is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ExactAdjunctionMixedPair

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {adj : F ⊣ G} {X : C} {Y : D}
  {P : ProjectiveResolution (F.obj X)} {I : InjectiveResolution Y}
  {Q : ProjectiveResolution X} {J : InjectiveResolution (G.obj Y)}

/-- The actual counit-side map returns the original given D-model class after the unit-side map. -/
theorem toTarget_toSource (c : ExactAdjunctionMixedPair adj P I Q J) (n : ℕ)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    c.toTarget n (c.toSource n z) = z := by
  apply ProjectiveResolution.mixedExtClass_injective P I n
  rw [toTarget_ext_read, toSource_ext_read, Equiv.symm_apply_apply]

/-- The actual unit-side map returns the original given C-model class after the counit-side map. -/
theorem toSource_toTarget (c : ExactAdjunctionMixedPair adj P I Q J) (n : ℕ)
    (z : CohomologyClass Q.cochainComplex J.cochainComplex (n : ℤ)) :
    c.toSource n (c.toTarget n z) = z := by
  apply ProjectiveResolution.mixedExtClass_injective Q J n
  rw [toSource_ext_read, toTarget_ext_read, Equiv.apply_symm_apply]

/-- The original paired maps compose to the identity additive map on D-model classes. -/
theorem toTarget_comp_toSource (c : ExactAdjunctionMixedPair adj P I Q J) (n : ℕ) :
    (c.toTarget n).comp (c.toSource n) =
      AddMonoidHom.id (CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) := by
  apply AddMonoidHom.ext
  intro z
  exact toTarget_toSource c n z

/-- The original paired maps compose to the identity additive map on C-model classes. -/
theorem toSource_comp_toTarget (c : ExactAdjunctionMixedPair adj P I Q J) (n : ℕ) :
    (c.toSource n).comp (c.toTarget n) =
      AddMonoidHom.id (CohomologyClass Q.cochainComplex J.cochainComplex (n : ℤ)) := by
  apply AddMonoidHom.ext
  intro z
  exact toSource_toTarget c n z

/-- Different actual paired comparison choices retain the original unit-side class. -/
theorem toSource_independent (c c' : ExactAdjunctionMixedPair adj P I Q J) (n : ℕ)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    c.toSource n z = c'.toSource n z := by
  apply ProjectiveResolution.mixedExtClass_injective Q J n
  rw [toSource_ext_read, toSource_ext_read]

/-- Different actual paired comparison choices retain the original counit-side class. -/
theorem toTarget_independent (c c' : ExactAdjunctionMixedPair adj P I Q J) (n : ℕ)
    (z : CohomologyClass Q.cochainComplex J.cochainComplex (n : ℤ)) :
    c.toTarget n z = c'.toTarget n z := by
  apply ProjectiveResolution.mixedExtClass_injective P I n
  rw [toTarget_ext_read, toTarget_ext_read]

end CategoryTheory.ExactAdjunctionMixedPair
