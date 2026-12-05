/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProjectiveSpectrum.AwayLift
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Tests for lifts out of degree-zero homogeneous localizations
-/

@[expose] public section

#check @HomogeneousLocalization.Away.lift
#check @HomogeneousLocalization.Away.lift_mk_mul
#check @HomogeneousLocalization.Away.lift_algebraMap
#check @HomogeneousLocalization.Away.lift_congr
#check @HomogeneousLocalization.Away.lift_comp_awayMap
#check @HomogeneousLocalization.Away.lift_comp_map
#check @HomogeneousLocalization.Away.comp_lift
#check @AlgebraicGeometry.Proj.specMap_awayLift_awayι

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On `ℚ[X]` graded by degree, with `ρ` evaluation at `1` and `s = X`, the lift restricts to `ρ`
on the degree-zero part. -/
example (c : MvPolynomial.homogeneousSubmodule (Fin 1) ℚ 0) :
    HomogeneousLocalization.Away.lift (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)
        (MvPolynomial.eval fun _ => (1 : ℚ)) (MvPolynomial.X 0) (by simp)
        (algebraMap _ (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) (MvPolynomial.X 0)) c) =
      MvPolynomial.eval (fun _ => (1 : ℚ)) (c : MvPolynomial (Fin 1) ℚ) :=
  HomogeneousLocalization.Away.lift_algebraMap _ _ _ c
