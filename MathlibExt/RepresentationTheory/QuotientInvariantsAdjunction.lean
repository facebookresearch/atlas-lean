/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Inflation and normal-subgroup invariants

Inflation along G to G/S is the native restriction functor. Its right adjoint
is the native quotient representation on S-invariants, with its genuine G/S
action. The unit includes every vector of an inflated representation in its
S-invariants; the counit is the native invariant-submodule inclusion.

Restriction preserves limits and colimits, so this right adjoint sends
injectives to injectives. No exactness of subgroup invariants is assumed.
-/

@[expose] public noncomputable section

universe uk ug uv

open CategoryTheory CategoryTheory.Limits

namespace Rep

variable {k : Type uk} [CommRing k] {G : Type ug} [Group G]
variable (S : Subgroup G) [S.Normal]

/-- Exact inflation is left adjoint to the actual quotient representation on S-invariants. -/
def quotientInvariantsAdjunction :
    (resFunctor (k := k) (QuotientGroup.mk' S) : Rep.{uv} k (G ⧸ S) ⥤ Rep.{uv} k G) ⊣
      (quotientToInvariantsFunctor (k := k) S : Rep.{uv} k G ⥤ Rep.{uv} k (G ⧸ S)) where
  unit := {
    app := fun X => Rep.ofHom ⟨LinearMap.id.codRestrict _ (by
      intro x s
      change X.ρ ((QuotientGroup.mk' S) s.val) x = x
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff s.val).2 s.property]
      simp), fun q => QuotientGroup.induction_on q (fun g => by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        rfl)⟩
    naturality := by
      intro X Y f
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rfl }
  counit := {
    app := fun X => Rep.ofHom (X.ρ.quotientToInvariants_lift S)
    naturality := by
      intro X Y f
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      rfl }
  left_triangle_components := by
    intro X
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    rfl
  right_triangle_components := by
    intro X
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

/-- The native unit retains the original vector as its invariant-submodule coordinate. -/
@[simp]
lemma quotientInvariantsAdjunction_unit_apply (X : Rep.{uv} k (G ⧸ S)) (x : X.V) :
    (((quotientInvariantsAdjunction (k := k) S).unit.app X).hom x).val = x := rfl

/-- The native counit is the actual subgroup-invariant inclusion. -/
@[simp]
lemma quotientInvariantsAdjunction_counit_apply (X : Rep.{uv} k G)
    (x : ((quotientToInvariantsFunctor (k := k) S).obj X).V) :
    ((quotientInvariantsAdjunction (k := k) S).counit.app X).hom x = x.val := rfl

instance quotientToInvariantsFunctor_isRightAdjoint :
    (quotientToInvariantsFunctor (k := k) S : Rep.{uv} k G ⥤ Rep.{uv} k (G ⧸ S)).IsRightAdjoint :=
  (quotientInvariantsAdjunction (k := k) S).isRightAdjoint

instance quotientToInvariantsFunctor_additive :
    (quotientToInvariantsFunctor (k := k) S : Rep.{uv} k G ⥤ Rep.{uv} k (G ⧸ S)).Additive :=
  (quotientInvariantsAdjunction (k := k) S).right_adjoint_additive

/-- Exact inflation earns injective preservation for the genuine quotient-invariants functor. -/
instance quotientToInvariantsFunctor_preservesInjectiveObjects :
    (quotientToInvariantsFunctor (k := k) S : Rep.{uv} k G ⥤ Rep.{uv} k (G ⧸ S)).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (quotientInvariantsAdjunction (k := k) S)

end Rep
