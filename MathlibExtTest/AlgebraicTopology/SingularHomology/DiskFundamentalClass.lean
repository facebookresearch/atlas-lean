/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.DiskFundamentalClass
import Mathlib.Data.ZMod.Basic

/-! # Tests for the relative fundamental class of the disk -/

open AlgebraicTopology DiskPair CategoryTheory Limits

-- In dimension one the boundary is a difference, not a sum: check both signed coordinates
-- in the existing biproduct convention for the two endpoints of the interval.
example :
    let G := AddCommGrpCat.of ℤ
    let b := (relativeSingularBoundary AddCommGrpCat G 0).app _ (integralClass 1)
    let v := (sphereZeroH0Iso.{0} G).hom b
    (biprod.fst : G ⊞ G ⟶ G) v = -1 ∧ (biprod.snd : G ⊞ G ⟶ G) v = 1 := by
  intro G b v
  have h : v = (-biprodSignedDiagonal G) (1 : ℤ) := by
    have hb := boundary_integralClass 0
    have hcoords := congrArg (fun z => (sphereZeroH0Iso.{0} G).hom z) hb
    have e := ConcreteCategory.congr_hom
      (sphereZeroReducedH0Iso_inv_comp_ι_comp_sphereZeroH0Iso_hom.{0} G) (1 : ℤ)
    exact hcoords.trans e
  rw [h]
  constructor
  · exact ConcreteCategory.congr_hom (show (-biprodSignedDiagonal G) ≫ biprod.fst = -𝟙 G by simp)
      (1 : ℤ)
  · exact ConcreteCategory.congr_hom (show (-biprodSignedDiagonal G) ≫ biprod.snd = 𝟙 G by simp)
      (1 : ℤ)

-- In every dimension, no even multiple of the localized class equals the class itself.
example (n : ℕ) (x : TopCat.ball.{0} n) :
    let g := ((relativeSingularHomologyFunctor AddCommGrpCat (AddCommGrpCat.of ℤ) n).map
      (localization x)) (integralClass n)
    ¬ ∃ z : ℤ, z • (2 : ℤ) • g = g := by
  rintro g ⟨z, h⟩
  have h' : (z * 2) • g = (1 : ℤ) • g := by simpa only [mul_smul, one_smul] using h
  have e := (bijective_zsmul_localization_integralClass x).injective h'
  omega

-- With non-field coefficients, prescribing the generator at one point still produces a
-- class whose double is nonzero at every interior point: no division by two is involved.
example (n : ℕ) (x : TopCat.ball.{0} n) :
    let R := ZMod 4
    let F := relativeSingularHomologyFunctor.{0} (ModuleCat.{0} R) (ModuleCat.of R R) n
    ∀ g : F.obj (TopPair.ofSubset (X := TopCat.disk n) ({TopCat.ballInclusion n x}ᶜ)),
      Function.Bijective (fun r : R => r • g) → ∃ c, (F.map (localization x)).hom c = g ∧
        ∀ y : TopCat.ball.{0} n, (2 : R) • (F.map (localization y)).hom c ≠ 0 := by
  intro R F g hg
  obtain ⟨c, ⟨hx, hy⟩, _⟩ := existsUnique_of_localGenerator x R g hg
  refine ⟨c, hx, fun y h => ?_⟩
  have e := (hy y).injective (a₁ := (2 : R)) (a₂ := (0 : R)) (by simpa only [zero_smul] using h)
  exact (by decide : (2 : ZMod 4) ≠ 0) e
