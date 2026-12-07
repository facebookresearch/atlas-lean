/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CentralScalarAllDegrees

import Mathlib.Tactic.NormNum.Prime
#check @Rep.centralHom
#check @Rep.centralHom_hom_apply
#check @Rep.centralHom_comm
#check @groupCohomology.map_eq_map_of_naturality
#check @groupCohomology.map_centralHom_eq_id
#check @groupCohomology.isZero_of_central_smul
#check @Matrix.GeneralLinearGroup.isZero_groupCohomology_stdRep
#check @Matrix.GeneralLinearGroup.isZero_groupCohomology_stdRep_zmod

-- `H²(GL₂(𝔽₅), 𝔽₅²) = 0`.
example : CategoryTheory.Limits.IsZero
    (groupCohomology (Rep.of (Matrix.GeneralLinearGroup.stdRep (Fin 2) (ZMod 5))) 2) :=
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  Matrix.GeneralLinearGroup.isZero_groupCohomology_stdRep_zmod 5 (by norm_num) 2

-- Over `ℚ`, `H⁷(GL₃(ℚ), ℚ³) = 0`.
example : CategoryTheory.Limits.IsZero
    (groupCohomology (Rep.of (Matrix.GeneralLinearGroup.stdRep (Fin 3) ℚ)) 7) :=
  Matrix.GeneralLinearGroup.isZero_groupCohomology_stdRep (Fin 3) ℚ (by norm_num) 7

-- In a commutative group every element is central, so it acts trivially on `Hⁿ`.
example {k G : Type} [CommRing k] [CommGroup G] (A : Rep k G) (g : G) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G)
        (Rep.centralHom A g (Subgroup.mem_center_iff.2 fun h => mul_comm h g)) n =
      CategoryTheory.CategoryStruct.id _ :=
  groupCohomology.map_centralHom_eq_id A _ n

-- If a central `z` acts by `-1` over `ℚ`, every `Hⁿ` vanishes (`-1 - 1 = -2` is a unit).
example {G : Type} [Group G] (A : Rep ℚ G) {z : G} (hz : z ∈ Subgroup.center G)
    (hρ : ∀ v, A.ρ z v = (-1 : ℚ) • v) (n : ℕ) :
    CategoryTheory.Limits.IsZero (groupCohomology A n) :=
  groupCohomology.isZero_of_central_smul A hz (by norm_num) hρ n

-- The same in universe `1`, over a ring in which `2` is a unit.
example {k G : Type 1} [CommRing k] [Group G] (A : Rep k G) {z : G}
    (hz : z ∈ Subgroup.center G) (h2 : IsUnit (2 : k)) (hρ : ∀ v, A.ρ z v = (-1 : k) • v)
    (n : ℕ) : CategoryTheory.Limits.IsZero (groupCohomology A n) := by
  have hc : IsUnit ((-1 : k) - 1) := by
    rw [show (-1 : k) - 1 = -2 by ring]
    exact h2.neg
  exact groupCohomology.isZero_of_central_smul A hz hc hρ n
