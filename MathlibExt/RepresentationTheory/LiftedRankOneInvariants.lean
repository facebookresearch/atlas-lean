/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Algebra.Module.ULift

/-!
# Lifted rank-one representations and invariant vectors

The actual rank-one object is the trivial representation on ULift k. Its
carrier and the coefficient representation live in the common maximum of
the scalar and coefficient universes; the group universe is independent.
Evaluation at the lifted unit and a↦a.down·v give inverse linear maps.
The coefficient naturality square retains the original representation map.
-/

@[expose] public noncomputable section

universe uk ug uv

open CategoryTheory CategoryTheory.Limits Opposite

namespace Rep

variable {k : Type uk} [CommRing k] {G : Type ug} [Group G]

/-- The actual lifted free rank-one object, with trivial group action. -/
abbrev liftedRankOne : Rep.{max uk uv} k G := trivial k G (ULift.{uv} k)

/-- Evaluation at the lifted unit identifies actual representation morphisms with invariant vectors. -/
def invariantsLiftedHomLinearEquiv (M : Rep.{max uk uv} k G) :
    M.ρ.invariants ≃ₗ[k] (liftedRankOne (k := k) (G := G) ⟶ M) where
  toFun v := Rep.ofHom ⟨{
    toFun := fun a => a.down • v.val
    map_add' := fun a b => add_smul a.down b.down v.val
    map_smul' := fun a b => (smul_smul a b.down v.val).symm }, fun g => by
      apply LinearMap.ext
      intro a
      change a.down • v.val = M.ρ g (a.down • v.val)
      rw [map_smul, v.property g]⟩
  invFun f := ⟨f.hom (ULift.up 1), fun g => by
    simpa only [trivial_ρ, Representation.trivial_apply, LinearMap.id_apply] using
      (hom_comm_apply f g (ULift.up (1 : k))).symm⟩
  left_inv v := by apply Subtype.ext; exact one_smul k v.val
  right_inv f := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    have ha : a.down • (ULift.up (1 : k) : ULift.{uv} k) = a := by
      apply ULift.ext
      exact mul_one a.down
    change a.down • f.hom (ULift.up 1) = f.hom a
    simpa only [Representation.IntertwiningMap.toLinearMap_apply, RingHom.id_apply, ha] using
      (f.hom.map_smul a.down (ULift.up (1 : k))).symm
  map_add' v w := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    exact smul_add a.down v.val w.val
  map_smul' a v := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro b
    exact smul_comm b.down a v.val

/-- The lifted represented-Hom comparison is natural in the actual coefficient map. -/
def invariantsLiftedHomIso :
    (invariantsFunctor k G : Rep.{max uk uv} k G ⥤ ModuleCat k) ≅
      (linearCoyoneda k (Rep.{max uk uv} k G)).obj (op (liftedRankOne (k := k) (G := G))) :=
  NatIso.ofComponents (fun M => (invariantsLiftedHomLinearEquiv M).toModuleIso) (by
    intro M M' f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    change a.down • f.hom v.val = f.hom (a.down • v.val)
    exact (f.hom.map_smul a.down v.val).symm)

@[simp]
lemma invariantsLiftedHomIso_hom_apply (M : Rep.{max uk uv} k G)
    (v : M.ρ.invariants) (a : ULift.{uv} k) :
    (((invariantsLiftedHomIso (k := k) (G := G)).hom.app M).hom v).hom a =
      a.down • v.val := rfl

@[simp]
lemma invariantsLiftedHomIso_inv_apply (M : Rep.{max uk uv} k G)
    (f : liftedRankOne (k := k) (G := G) ⟶ M) :
    (((invariantsLiftedHomIso (k := k) (G := G)).inv.app M).hom f).val =
      f.hom (ULift.up 1) := rfl

/-- The ordinary coefficient square is literal postcomposition of the corresponding Hom map. -/
lemma invariantsLiftedHomIso_coefficient {M M' : Rep.{max uk uv} k G} (f : M ⟶ M')
    (v : M.ρ.invariants) :
    (invariantsLiftedHomLinearEquiv M') ((invariantsFunctor k G).map f v) =
      invariantsLiftedHomLinearEquiv M v ≫ f := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro a
  change a.down • f.hom v.val = f.hom (a.down • v.val)
  exact (f.hom.map_smul a.down v.val).symm

end Rep
