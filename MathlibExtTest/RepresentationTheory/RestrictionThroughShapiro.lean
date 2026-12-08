/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.RestrictionThroughShapiro
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestriction

open CategoryTheory MathlibExt.RepresentationTheory.RestrictionThroughShapiroWanted

namespace MathlibExtTest.RepresentationTheory.RestrictionThroughShapiro

universe u

/-- Restriction is natural in the representation: restricting along `H ≤ G` and then mapping
by `f` is the same as mapping by `f` and then restricting. -/
theorem map_subtype_naturality {k G : Type u} [CommRing k] [Group G] (H : Subgroup G)
    {A B : Rep.{u} k G} (f : A ⟶ B) (n : ℕ) :
    groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n ≫
        groupCohomology.map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map f) n =
      groupCohomology.map (MonoidHom.id G) f n ≫
        groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype B)) n := by
  have hA := map_subtype_eq_map_unit_comp_coindIso H A n
  have hB := map_subtype_eq_map_unit_comp_coindIso H B n
  have hnat :
      groupCohomology.map (MonoidHom.id G)
          (Rep.coindMap H.subtype ((Rep.resFunctor H.subtype).map f)) n ≫
          (groupCohomology.coindIso (Rep.res H.subtype B) n).hom =
        (groupCohomology.coindIso (Rep.res H.subtype A) n).hom ≫
          groupCohomology.map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map f) n :=
    groupCohomology.coindIso_hom_naturality _ n
  have hunit := NatTrans.naturality ((Rep.resCoindAdjunction k H.subtype).unit) f
  simp only [Functor.id_map, Functor.comp_map, Rep.coindFunctor_map] at hunit
  rw [hA, hB, Category.assoc, ← hnat, ← groupCohomology.map_id_comp_assoc, ← hunit,
    groupCohomology.map_id_comp_assoc]

/-! ## Restriction on `C₄` with its even-exponent subgroup -/

/-- The cyclic group of order four, written multiplicatively. -/
abbrev C4 := Multiplicative (ZMod 4)

/-- The generator `r` of `C4`. -/
def gen : C4 := Multiplicative.ofAdd 1

/-- The subgroup `{1, r²}` of `C4`: the even exponents. -/
def evenSub : Subgroup C4 where
  carrier := {x | (Multiplicative.toAdd x).val % 2 = 0}
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

/-- Membership in `evenSub` is the parity of the exponent. -/
lemma mem_evenSub {x : C4} : x ∈ evenSub ↔ (Multiplicative.toAdd x).val % 2 = 0 := Iff.rfl

instance : DecidablePred (· ∈ evenSub) := fun _ => decidable_of_iff _ mem_evenSub.symm

/-- `evenSub` is proper: the generator has odd exponent. -/
lemma gen_not_mem_evenSub : gen ∉ evenSub := by decide

/-- `r²` lies in `evenSub`: its exponent `2` is even. -/
lemma genSq_mem_evenSub : gen * gen ∈ evenSub := by decide

/-- The trivial representation of `C4` on `ZMod 2`. -/
noncomputable abbrev A2 : Rep (ZMod 2) C4 := Rep.trivial (ZMod 2) C4 (ZMod 2)

/-- `evenSub` has index two, witnessed by the generator. -/
lemma evenSub_index : evenSub.index = 2 := by
  rw [Subgroup.index_eq_two_iff_exists_notMem_and]
  exact ⟨gen, gen_not_mem_evenSub, by decide⟩

/-- Corestriction after restriction for `evenSub` is multiplication by the index `2`: the
restriction equation for the trivial `ZMod 2`-representation in degree `1`, composed with
corestriction, is the explicitly computed map `2 • 𝟙`. -/
example : groupCohomology.map evenSub.subtype (𝟙 (Rep.res evenSub.subtype A2)) 1 ≫
    groupCohomology.cor evenSub A2 1 = 2 • 𝟙 (groupCohomology A2 1) := by
  have hres := map_subtype_eq_map_unit_comp_coindIso evenSub A2 1
  rw [hres, groupCohomology.cor, Category.assoc, Iso.hom_inv_id_assoc,
    ← groupCohomology.map_id_comp, Rep.resCoindUnit_comp_coindResCounit,
    groupCohomology.map_id_nsmul, evenSub_index]

end MathlibExtTest.RepresentationTheory.RestrictionThroughShapiro
