/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.SphereLocalVanishing

/-!
# Tests for the vanishing of local homology of spheres

Local homology of the unit circle vanishes outside degree `1`, for any coefficient group.
-/

open CategoryTheory Limits AlgebraicTopology

namespace MathlibExtTest.AlgebraicTopology.SingularHomology.SphereLocalVanishing

example (G : AddCommGrpCat.{0}) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    IsZero (localSingularHomology G 0
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) x) :=
  isZero_localSingularHomology_of_homeomorph_sphere G (m := 1)
    (M := TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) x zero_ne_one

end MathlibExtTest.AlgebraicTopology.SingularHomology.SphereLocalVanishing
