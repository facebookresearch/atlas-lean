/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCorestrictionInjective
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierSurjectivePullback
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Transfer through an inclusion and a surjective projection

The second-factor inclusion C₂ → C₂ × C₂ has image equal to the kernel of the first
projection. That image has index two. On trivial integer coefficients, restriction followed
by corestriction through the actual injective homomorphism sends the native H⁰ basis class
to a class with coordinate two, which is nonzero.

The two coefficient comparisons retain the integer three. The final square specializes
canonical transfer under the surjective first projection and its actual preimage subgroup.
-/

open CategoryTheory groupCohomology
noncomputable section
set_option autoImplicit false

namespace SchreierMorphismIntegerTests

private abbrev C := Multiplicative (ZMod 2)
private abbrev G := C × C
private abbrev inclusion : C →* G := MonoidHom.inr C C
private abbrev projection : G →* C := MonoidHom.fst C C
private abbrev s : C := Multiplicative.ofAdd (1 : ZMod 2)

private lemma inclusion_injective : Function.Injective inclusion := by
  intro x y h
  exact congrArg Prod.snd h

private lemma projection_surjective : Function.Surjective projection :=
  fun x => ⟨(x, 1), rfl⟩

private lemma range_eq_ker : inclusion.range = projection.ker := by
  apply Subgroup.ext
  intro g
  change (∃ x : C, (1, x) = g) ↔ g.1 = 1
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro h
    exact ⟨g.2, Prod.ext h.symm rfl⟩

private lemma index_two : inclusion.range.index = 2 := by
  rw [range_eq_ker, Subgroup.index_ker projection]
  have hr : projection.range = ⊤ := MonoidHom.range_eq_top.mpr projection_surjective
  rw [hr]
  let topCoordinate : (⊤ : Subgroup C) ≃ C :=
    ⟨Subtype.val, fun x => ⟨x, trivial⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr topCoordinate, Nat.card_eq_fintype_card]
  decide

private abbrev A : Rep ℤ G := Rep.trivial ℤ G ℤ
private abbrev B : Rep ℤ C := Rep.trivial ℤ C ℤ
private abbrev e := H0IsoOfIsTrivial A
private abbrev basis : H0 A := e.inv.hom (1 : ℤ)
private abbrev restriction : H0 A ⟶ H0 (Rep.res inclusion A) :=
  map inclusion (𝟙 (Rep.res inclusion A)) 0
private abbrev restrictedBasis : H0 (Rep.res inclusion A) := restriction.hom basis
private abbrev cor := schreierCorestrictionOfInjective inclusion inclusion_injective A 0

private lemma basis_coord : e.hom.hom basis = (1 : ℤ) := by
  change (e.inv ≫ e.hom).hom (1 : ℤ) = 1
  rw [e.inv_hom_id]
  rfl

private lemma cor_basis : cor.hom restrictedBasis = (2 : ℕ) • basis := by
  have h := congrArg (fun f : H0 A ⟶ H0 A => f.hom basis)
    (schreierCorestrictionOfInjective_restriction inclusion inclusion_injective A 0)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_nsmul,
    LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply, index_two] using h

private lemma cor_coord : e.hom.hom (cor.hom restrictedBasis) = (2 : ℤ) := by
  rw [cor_basis, map_nsmul, basis_coord]
  rfl

example : inclusion s ≠ 1 := by
  intro h
  have hs : s = 1 := congrArg Prod.snd h
  exact (by decide : s ≠ 1) hs

example : projection (inclusion s) = 1 := rfl
example : projection (s, 1) = s := rfl
example : inclusion.range = projection.ker := range_eq_ker
example : inclusion.range.index = 2 := index_two
example : e.hom.hom basis = (1 : ℤ) := basis_coord
example : e.hom.hom (cor.hom restrictedBasis) = (2 : ℤ) := cor_coord

example : cor.hom restrictedBasis ≠ 0 := by
  intro h
  have he := congrArg e.hom.hom h
  rw [cor_coord, map_zero] at he
  exact (by decide : (2 : ℤ) ≠ 0) he

example : (injectiveRangeResIso inclusion inclusion_injective A).hom (3 : ℤ) = 3 :=
  injectiveRangeResIso_hom_apply inclusion inclusion_injective A 3

example : (comapSubgroupResIso projection (⊥ : Subgroup C) B).hom (3 : ℤ) = 3 :=
  comapSubgroupResIso_hom_apply projection (⊥ : Subgroup C) B 3

example :
    schreierCorestriction (⊥ : Subgroup C) B 0 ≫
        map projection (𝟙 (Rep.res projection B)) 0 =
      map (projection.subgroupComap (⊥ : Subgroup C))
          (comapSubgroupResIso projection (⊥ : Subgroup C) B).hom 0 ≫
        schreierCorestriction ((⊥ : Subgroup C).comap projection) (Rep.res projection B) 0 :=
  schreierCorestriction_comapSurjective projection projection_surjective B 0

end SchreierMorphismIntegerTests
