/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EqualParityImagesAndTwoPointFibersForTwoSingularModularMatrices

open MetaMathlibExt

example : ¬IsUnit (!![1, 4; 3, 2] : Matrix (Fin 2) (Fin 2) (ZMod 14)) :=
  equal_parity_images_and_two_point_fibers_for_two_singular_modular_matrices.2.2.2.1
