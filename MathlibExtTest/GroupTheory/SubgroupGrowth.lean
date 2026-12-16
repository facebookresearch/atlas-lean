/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SubgroupGrowth
import MathlibExt.GroupTheory.IntWordMetric

/-!
# Growth types along a chain of finitely generated subgroups

`MathlibExtTest.GroupTheory.SubgroupGrowth.growthType_le_of_nested_subgroups` derives a
comparison of growth types by applying subgroup quasi-domination twice and transitivity.
The concrete tests use the nontrivial proper subgroup of even integers in the infinite
cyclic group.
-/

public section

namespace MathlibExtTest.GroupTheory.SubgroupGrowth

open MathlibExt.GroupTheory.SubgroupGrowthWanted

/-- `MathlibExtTest.GroupTheory.SubgroupGrowth.growthType_le_of_nested_subgroups` compares
an iterated finitely generated subgroup with the ambient finitely generated group. -/
theorem growthType_le_of_nested_subgroups {G ι κ ν : Type*} [Group G]
    [Finite ι] [Finite κ] [Finite ν] (S : Group.Generators G ι) (H : Subgroup G)
    (T : Group.Generators H κ) (K : Subgroup H) (U : Group.Generators K ν) :
    GrowthComparison.growthType (growthFunction U) ≤
      GrowthComparison.growthType (growthFunction S) := by
  apply toAntisymmetrization_le_toAntisymmetrization_iff.mpr
  exact (growth_quasiDominated_of_subgroup T K U).trans
    (growth_quasiDominated_of_subgroup S H T)

private def double : Multiplicative ℤ →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (2 * Multiplicative.toAdd g)
  map_one' := by simp
  map_mul' g h := by simp [mul_add]

private def evenSubgroup : Subgroup (Multiplicative ℤ) := double.range

private noncomputable def evenGenerators : Group.Generators evenSubgroup Unit :=
  Group.Generators.intGenerators.map double.rangeRestrict
    double.rangeRestrict_surjective

example : Multiplicative.ofAdd (2 : ℤ) ∈ evenSubgroup ∧
    Multiplicative.ofAdd (2 : ℤ) ≠ 1 ∧
    Multiplicative.ofAdd (1 : ℤ) ∉ evenSubgroup := by
  refine ⟨⟨Multiplicative.ofAdd 1, by rfl⟩, by decide, ?_⟩
  rintro ⟨g, hg⟩
  have h : 2 * Multiplicative.toAdd g = 1 := congrArg Multiplicative.toAdd hg
  omega

example : GrowthComparison.QuasiDominated (growthFunction evenGenerators)
    (growthFunction Group.Generators.intGenerators) :=
  growth_quasiDominated_of_subgroup Group.Generators.intGenerators
    evenSubgroup evenGenerators

end MathlibExtTest.GroupTheory.SubgroupGrowth
