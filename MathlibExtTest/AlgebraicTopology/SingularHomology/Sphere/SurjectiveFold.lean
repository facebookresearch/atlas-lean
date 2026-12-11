/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.SurjectiveFold
import Mathlib.Data.ZMod.Basic

open AlgebraicTopology AlgebraicTopology.SphereFold CategoryTheory

noncomputable section

-- On the actual two-sphere, two successive folds are still onto. The top homology degree
-- kills the class 3 modulo 8, despite every target point having a preimage.
example : Function.Surjective (standard 1 ≫ standard 1) ∧
    reducedSphereDegreeEndomorphism (AddCommGrpCat.of (ZMod 8)) 2 (standard 1 ≫ standard 1)
      (3 : ZMod 8) = 0 := by
  have h := standard_surjective_degree_zero 1
  refine ⟨h.1.comp h.1, ?_⟩
  rw [reducedSphereDegreeEndomorphism_comp, h.2.2, Limits.comp_zero]; rfl

-- The quotient is surjective even on the four-sphere, but no continuous selection of a
-- preimage at every point can exist, even if the selection is not required to be based.
example : (∀ y : TopCat.sphere.{0} 4, ∃ x, standard 3 x = y) ∧
    ¬ ∃ g : TopCat.sphere.{0} 4 ⟶ TopCat.sphere.{0} 4, Function.RightInverse g (standard 3) := by
  refine ⟨(standard_surjective_degree_zero 3).1, ?_⟩
  rintro ⟨g, hg⟩
  have he : g ≫ standard 3 = 𝟙 _ := by
    apply TopCat.hom_ext; ext x; exact hg x
  apply no_homotopy_section 3 g
  rw [he]; exact ⟨TopCat.Homotopy.refl _⟩

-- The constant map on S⁰ really has zero reduced degree but is not onto: this fails in
-- dimension zero for a geometric reason, not because the degree is unavailable there.
example : let p : TopCat.sphere.{0} 0 := ULift.up (northPt 0)
    let k : TopCat.sphere.{0} 0 ⟶ TopCat.sphere.{0} 0 := TopCat.ofHom (ContinuousMap.const _ p)
    reducedSphereDegreeEndomorphism (AddCommGrpCat.of ℤ) 0 k = 0 ∧ ¬ Function.Surjective k := by
  intro p k
  have h : reducedSphereDegreeEndomorphism (AddCommGrpCat.of ℤ) 0 k = 0 := by
    apply reducedSphereDegreeEndomorphism_eq_zero_of_factorization _ _
      (TopCat.ofHom (ContinuousMap.const _ PUnit.unit))
      (TopCat.ofHom (ContinuousMap.const PUnit p)) rfl
    exact isZero_reducedSingularHomology_of_contractible AddCommGrpCat _ _ PUnit
  exact ⟨h, fun hs => (Nat.lt_irrefl 0) ((exists_surjective_degree_zero_iff 0).mp ⟨k, hs, h⟩)⟩
