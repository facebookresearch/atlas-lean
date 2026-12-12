/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.QuotientInvariantsAdjunction
public import MathlibExt.CategoryTheory.Abelian.RightDerived.NaturalEndomorphism

/-!
# Actual quotient action on right-derived normal-subgroup invariants

For a commutative group, each group element gives a natural endomorphism of
the identity representation functor. Native normal-subgroup invariants send
this map to the actual quotient-group action. Deriving that equality through
the original coefficient and homology maps identifies every quotient action
on Rn invariants. Triviality for trivial coefficients follows before choosing
or constructing a native cohomology comparison.
-/

@[expose] public noncomputable section

universe uk ug uv

open CategoryTheory CategoryTheory.Limits

namespace Rep

variable {k : Type uk} [CommRing k] {G : Type ug} [CommGroup G]

/-- The group action is a natural representation endomorphism because G is commutative. -/
def centralAction (g : G) : 𝟭 (Rep.{uv} k G) ⟶ 𝟭 (Rep.{uv} k G) where
  app M := Rep.ofHom ⟨M.ρ g, fun h => by
    change M.ρ g * M.ρ h = M.ρ h * M.ρ g
    rw [← M.ρ.map_mul, ← M.ρ.map_mul, mul_comm]⟩
  naturality := by
    intro M L f
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact (hom_comm_apply f g x).symm

variable (N : Subgroup G) [N.Normal]

/-- Native normal-subgroup invariants retain the actual quotient-action coordinate. -/
lemma quotientInvariants_centralAction (g : G) :
    CategoryTheory.Functor.whiskerRight (centralAction (k := k) g)
        (quotientToInvariantsFunctor (k := k) N) =
      CategoryTheory.Functor.whiskerLeft (quotientToInvariantsFunctor (k := k) N)
        (centralAction (k := k) ((QuotientGroup.mk' N) g)) := by
  apply NatTrans.ext
  intro M
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

variable [HasInjectiveResolutions (Rep.{uv} k G)]

/-- The quotient action is the original derived coefficient map, earned through actual
resolution components and homology, rather than supplied as a comparison condition. -/
lemma rightDerivedQuotientInvariants_action (M : Rep.{uv} k G)
    (I : InjectiveResolution M) (n : ℕ) (g : G) :
    (((quotientToInvariantsFunctor (k := k) N).rightDerived n).obj M).ρ
        ((QuotientGroup.mk' N) g) =
      (((quotientToInvariantsFunctor (k := k) N).rightDerived n).map
        ((centralAction (k := k) g).app M)).hom.toLinearMap := by
  let F : Rep.{uv} k G ⥤ Rep.{uv} k (G ⧸ N) := quotientToInvariantsFunctor (k := k) N
  have h := congrArg (fun α : F ⟶ F => (NatTrans.rightDerived α n).app M)
    (quotientInvariants_centralAction (k := k) N g)
  rw [F.rightDerived_whiskerRight_id_app (centralAction (k := k) g) M I n,
    F.rightDerived_whiskerLeft_id_app
      (centralAction (k := k) ((QuotientGroup.mk' N) g)) M I n] at h
  exact congrArg (fun f => f.hom.toLinearMap) h.symm

private lemma centralAction_app_eq_id (M : Rep.{uv} k G) [M.IsTrivial] (g : G) :
    (centralAction (k := k) g).app M = 𝟙 M := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  exact Representation.isTrivial_apply M.ρ g x

/-- Every quotient action on the actual derived object is trivial for trivial coefficients. -/
instance rightDerivedQuotientInvariants_isTrivial (M : Rep.{uv} k G) [M.IsTrivial]
    (n : ℕ) : (((quotientToInvariantsFunctor (k := k) N).rightDerived n).obj M).IsTrivial where
  out q := QuotientGroup.induction_on q (fun g => by
    change (((quotientToInvariantsFunctor (k := k) N).rightDerived n).obj M).ρ
      ((QuotientGroup.mk' N) g) = LinearMap.id
    rw [rightDerivedQuotientInvariants_action N M (injectiveResolution M) n g,
      centralAction_app_eq_id, Functor.map_id]
    rfl)

end Rep
