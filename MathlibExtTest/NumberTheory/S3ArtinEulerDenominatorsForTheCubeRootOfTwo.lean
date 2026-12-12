/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.S3ArtinEulerDenominatorsForTheCubeRootOfTwo

open MetaMathlibExt Equiv

example : ∀ x : ZMod 7, x ^ 3 ≠ 2 :=
  (s3_artin_euler_denominators_for_the_cube_root_of_two (1 : ℤ) (1 : Perm (Fin 3))).2.2.2.2.2
