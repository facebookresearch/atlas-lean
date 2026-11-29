/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProjectiveSpectrum.AwayLift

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
