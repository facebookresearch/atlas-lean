/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Finite-index restriction preserves injectives

Native coinduction is both a right adjoint and, for finite right cosets, a
left adjoint to restriction. Its right-adjoint limit preservation supplies
monomorphism preservation, so its actual left adjunction proves that
restriction sends injectives to injectives. Restriction already preserves
all limits, colimits and homology through the native APIs.
-/

@[expose] public noncomputable section

universe uk ug uv

open CategoryTheory CategoryTheory.Limits

namespace Rep

variable {k : Type uk} [CommRing k] {G : Type ug} [Group G]
variable (N : Subgroup G) [Finite (Quotient (QuotientGroup.rightRel N))]

instance resFunctor_preservesInjectiveObjects_of_finiteCosets :
    (resFunctor (k := k) N.subtype :
      Rep.{max uk ug uv} k G ⥤ Rep.{max uk ug uv} k N).PreservesInjectiveObjects := by
  classical
  let : Fintype (Quotient (QuotientGroup.rightRel N)) := Fintype.ofFinite _
  letI : Finite (G ⧸ N) := Finite.of_equiv
    (Quotient (QuotientGroup.rightRel N))
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel N)
  letI : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  letI : (coindFunctor.{max uk ug uv} k N.subtype).IsRightAdjoint :=
    (resCoindAdjunction.{max uk uv, uk, ug, ug} k N.subtype).isRightAdjoint
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (coindResAdjunction.{uv, uk, ug} k N)

end Rep
