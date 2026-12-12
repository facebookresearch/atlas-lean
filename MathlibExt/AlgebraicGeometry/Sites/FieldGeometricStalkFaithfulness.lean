/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Sites.FieldGeometricStalkConservativity

/-!
# Faithfulness of the prescribed geometric and Galois stalk

A prescribed separable-closure point forms a conservative singleton family. The native
joint faithfulness theorem therefore gives a faithful common-height additive stalk. The
Galois stalk is faithful as well because forgetting its action is that same stalk functor.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory
universe u w
namespace AlgebraicGeometry.Scheme.DerivedSections
attribute [local instance] IsSepClosure.sep_closed
variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω]

/-- The common-height prescribed geometric stalk distinguishes additive sheaf morphisms. -/
instance fieldPrescribedCommonStalk_faithful :
    (smallEtaleCommonGeometricStalk.{u, w} (Spec.algebraMap k Ω)).Faithful := by
  constructor
  intro Q Q' f g hfg
  have hj := (fieldPrescribedCommonPointFamily_conservative.{u, w} k Ω).jointlyFaithful
    AddCommGrpCat.{max u w}
  apply hj.map_injective
  rintro ⟨Φ, hΦ⟩
  obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff _ Φ).mp hΦ
  exact hfg

/-- Keeping the continuous Galois action on the stalk does not lose morphism faithfulness. -/
instance fieldGeometricStalkGaloisFunctor_faithful :
    (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).Faithful := by
  constructor
  intro Q Q' f g hfg
  apply (smallEtaleCommonGeometricStalk.{u, w} (Spec.algebraMap k Ω)).map_injective
  exact congrArg (DiscreteAbelianAction.forget Gal(Ω/k)).map hfg

end AlgebraicGeometry.Scheme.DerivedSections
