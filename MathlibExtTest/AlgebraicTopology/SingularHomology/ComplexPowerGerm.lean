/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.ComplexPowerGerm
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Exponential

open CategoryTheory AlgebraicTopology ComplexPlaneDegree Set
noncomputable section
namespace ComplexPowerGermTest

-- This factor is nowhere zero but depends on the conjugate variable. The local power
-- computation is topological and does not require the perturbed map to be holomorphic.
private def twist (k : ℕ) : C(ℂ, ℂ) :=
  ⟨fun z ↦ z ^ k * Complex.exp (star z), by fun_prop⟩

private def pairTwist (k : ℕ) : TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ) ⟶
    TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ) :=
  TopPair.ofHom (TopCat.ofHom (twist k)) (TopCat.subspaceMap (TopCat.ofHom (twist k))
    (show MapsTo (twist k) {0}ᶜ {0}ᶜ from fun z hz ↦
      mul_ne_zero (pow_ne_zero k hz) (Complex.exp_ne_zero (star z)))) (by ext; rfl)

example (k : ℕ) (x : localSingularHomology (AddCommGrpCat.of ℤ) 2 (TopCat.of ℂ) 0) :
    ((relativeSingularHomologyFunctor _ (AddCommGrpCat.of ℤ) 2).map (pairTwist k)) x = k • x := by
  have h := power_factor (D := ℂ) 0 (𝟙 _) (pairTwist k) k
    (⟨fun z ↦ Complex.exp (star z), by fun_prop⟩ : C(ℂ, ℂ))
    (fun z ↦ Complex.exp_ne_zero _) (fun _ ↦ rfl) x
  exact h.trans (congrArg (k • ·) (ConcreteCategory.congr_hom
    ((relativeSingularHomologyFunctor _ (AddCommGrpCat.of ℤ) 2).map_id _) x))

end ComplexPowerGermTest
end
