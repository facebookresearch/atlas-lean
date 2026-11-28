/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferArbitraryIndependence
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# A nonzero canonical transfer in degree zero

For G=C₂×C₂ and the first-projection kernel H, the subgroup index is two. The native trivial
coefficient H⁰ comparison identifies the source basis class with the integer one. Restriction
followed by canonical corestriction has coordinate two, so its image is nonzero. Any chosen
transversal computes that same image. The coefficient morphism multiplication by three and
canonical coefficient naturality give coordinate six after mapping the restricted class.
-/

open CategoryTheory groupCohomology
noncomputable section
set_option autoImplicit false

namespace SchreierCanonicalIntegerH0Tests

private abbrev C := Multiplicative (ZMod 2)
private abbrev G := C × C
private abbrev projection : G →* C := MonoidHom.fst C C
private abbrev H := projection.ker
private lemma projection_surjective : Function.Surjective projection := fun x => ⟨(x, 1), rfl⟩

private lemma index_two : H.index = 2 := by
  change projection.ker.index = 2
  rw [Subgroup.index_ker projection]
  have hr : projection.range = ⊤ := MonoidHom.range_eq_top.mpr projection_surjective
  rw [hr]
  let topCoordinate : (⊤ : Subgroup C) ≃ C :=
    ⟨Subtype.val, fun x => ⟨x, trivial⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr topCoordinate, Nat.card_eq_fintype_card]
  decide

private abbrev A : Rep ℤ G := Rep.trivial ℤ G ℤ
private abbrev e := H0IsoOfIsTrivial A
private abbrev basis : H0 A := e.inv.hom (1 : ℤ)
private abbrev restriction : H0 A ⟶ H0 (Rep.res H.subtype A) :=
  map H.subtype (𝟙 (Rep.res H.subtype A)) 0
private abbrev restrictedBasis : H0 (Rep.res H.subtype A) := restriction.hom basis
private abbrev cor := schreierCorestriction H A 0
private def T : H.RightTransversal := default
private abbrev triple : A ⟶ A := Rep.ofHom ⟨(3 : ℤ) • LinearMap.id, fun _ => rfl⟩
private abbrev targetTriple : H0 A ⟶ H0 A := map (MonoidHom.id G) triple 0
private abbrev sourceTriple : H0 (Rep.res H.subtype A) ⟶ H0 (Rep.res H.subtype A) :=
  map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map triple) 0

private lemma basis_coord : e.hom.hom basis = (1 : ℤ) := by
  change (e.inv ≫ e.hom).hom (1 : ℤ) = 1
  rw [e.inv_hom_id]
  rfl

private lemma cor_basis : cor.hom restrictedBasis = (2 : ℕ) • basis := by
  have h := congrArg (fun f : H0 A ⟶ H0 A => f.hom basis)
    (schreierCorestriction_restriction H A 0)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_nsmul,
    LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply, index_two] using h

private lemma cor_coord : e.hom.hom (cor.hom restrictedBasis) = (2 : ℤ) := by
  rw [cor_basis, map_nsmul, basis_coord]
  rfl

private lemma mapped_cor_coord :
    e.hom.hom (targetTriple.hom (cor.hom restrictedBasis)) = (6 : ℤ) := by
  have hn := map_H0Iso_hom_f (A := A) (B := A)
    (f := MonoidHom.id G) (φ := triple)
  change targetTriple ≫ e.hom = e.hom ≫ triple.toModuleCatHom at hn
  have h := congrArg (fun f : H0 A ⟶ ModuleCat.of ℤ ℤ => f.hom (cor.hom restrictedBasis)) hn
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  change e.hom.hom (targetTriple.hom (cor.hom restrictedBasis)) =
    triple.hom (e.hom.hom (cor.hom restrictedBasis)) at h
  rw [cor_coord] at h
  exact h.trans (by rfl)

example : H.index = 2 := index_two
example : e.hom.hom basis = (1 : ℤ) := basis_coord
example : e.hom.hom (cor.hom restrictedBasis) = (2 : ℤ) := cor_coord

example : cor.hom restrictedBasis ≠ 0 := by
  intro h
  have he := congrArg e.hom.hom h
  rw [cor_coord, map_zero] at he
  exact (by norm_num : (2 : ℤ) ≠ 0) he

example : e.hom.hom ((corestrictionOfRightTransversal A T 0).hom restrictedBasis) =
    (2 : ℤ) := by
  rw [← schreierCorestriction_eq_of_rightTransversal H A T 0]
  exact cor_coord

example : e.hom.hom (cor.hom (sourceTriple.hom restrictedBasis)) = (6 : ℤ) := by
  have hn := schreierCorestriction_naturality H triple 0
  have h := congrArg (fun f : H0 (Rep.res H.subtype A) ⟶ H0 A => f.hom restrictedBasis) hn
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  have he := congrArg e.hom.hom h
  exact he.symm.trans mapped_cor_coord

end SchreierCanonicalIntegerH0Tests
