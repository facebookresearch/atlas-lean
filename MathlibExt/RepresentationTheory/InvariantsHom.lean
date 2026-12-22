/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.CategoryTheory.Linear.Yoneda
public import MathlibExt.CategoryTheory.Abelian.RightDerivedComparison

/-!
# Invariants as the represented linear Hom functor

An invariant vector defines a representation map from the trivial rank-one
module by a↦a·v. The inverse evaluates the actual representation morphism at 1.
The rank-one coefficient object k lives in its own carrier universe, while
the group universe is independent. These maps are inverse and natural in the
coefficient representation. Right
derivation uses the existing native natural-transformation comparison, so
its component maps retain the actual augmentation and homology maps.
-/

@[expose] public noncomputable section

universe uk ug

open CategoryTheory CategoryTheory.Limits Opposite

namespace Rep

variable {k : Type uk} [CommRing k] {G : Type ug} [Group G]

/-- The invariant vector and the map from the trivial free rank-one representation are
identified through their actual coordinates. -/
def invariantsHomLinearEquiv (M : Rep.{uk} k G) :
    M.ρ.invariants ≃ₗ[k] (trivial k G k ⟶ M) where
  toFun v := Rep.ofHom ⟨{
    toFun := fun a => a • v.val
    map_add' := fun a b => add_smul a b v.val
    map_smul' := fun a b => (smul_smul a b v.val).symm }, fun g => by
      apply LinearMap.ext
      intro a
      change a • v.val = M.ρ g (a • v.val)
      rw [map_smul, v.property g]⟩
  invFun f := ⟨f.hom 1, fun g => by
    simpa only [trivial_ρ, Representation.trivial_apply, LinearMap.id_apply] using
      (hom_comm_apply f g (1 : k)).symm⟩
  left_inv v := by
    apply Subtype.ext
    exact one_smul k v.val
  right_inv f := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    change a • f.hom (1 : k) = f.hom a
    simpa only [Representation.IntertwiningMap.toLinearMap_apply,
      RingHom.id_apply, smul_eq_mul, mul_one] using
      (f.hom.map_smul a (1 : k)).symm
  map_add' v w := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    exact smul_add a v.val w.val
  map_smul' a v := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro b
    exact smul_comm b a v.val

/-- The invariants functor is the actual represented linear Coyoneda functor. -/
def invariantsHomIso :
    (invariantsFunctor k G : Rep.{uk} k G ⥤ ModuleCat k) ≅
      (linearCoyoneda k (Rep.{uk} k G)).obj (op (trivial k G k)) :=
  NatIso.ofComponents (fun M => (invariantsHomLinearEquiv M).toModuleIso) (by
    intro M N f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    change a • f.hom v.val = f.hom (a • v.val)
    exact (f.hom.map_smul a v.val).symm)

@[simp]
lemma invariantsHomIso_hom_apply (M : Rep.{uk} k G) (v : M.ρ.invariants) (a : k) :
    (((invariantsHomIso (k := k) (G := G)).hom.app M).hom v).hom a = a • v.val := rfl

@[simp]
lemma invariantsHomIso_inv_apply (M : Rep.{uk} k G) (f : trivial k G k ⟶ M) :
    (((invariantsHomIso (k := k) (G := G)).inv.app M).hom f).val = f.hom 1 := rfl

/-- Ordinary right derivation applies to this actual natural isomorphism. -/
def rightDerivedInvariantsHomIso [HasInjectiveResolutions (Rep.{uk} k G)] (n : ℕ) :
    (invariantsFunctor k G).rightDerived n ≅
      ((linearCoyoneda k (Rep.{uk} k G)).obj (op (trivial k G k))).rightDerived n :=
  Functor.rightDerivedIsoOfNatIso (invariantsHomIso (k := k) (G := G)) n

/-- On an actual injective resolution, the comparison is the homology map of the
rank-one Hom transformation; no cohomology comparison is supplied as an input. -/
lemma rightDerivedInvariantsHomIso_app [HasInjectiveResolutions (Rep.{uk} k G)]
    (M : Rep.{uk} k G) (I : InjectiveResolution M) (n : ℕ) :
    (rightDerivedInvariantsHomIso (k := k) (G := G) n).hom.app M =
      (I.isoRightDerivedObj (invariantsFunctor k G) n).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (invariantsHomIso (k := k) (G := G)).hom
            (.up ℕ)).app I.cocomplex) n ≫
        (I.isoRightDerivedObj
          ((linearCoyoneda k (Rep.{uk} k G)).obj (op (trivial k G k))) n).inv :=
  I.rightDerived_app_eq (invariantsHomIso (k := k) (G := G)).hom n

end Rep
