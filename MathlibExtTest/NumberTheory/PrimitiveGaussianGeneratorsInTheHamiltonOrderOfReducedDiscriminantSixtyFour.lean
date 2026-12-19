/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
 MathlibExt.NumberTheory.PrimitiveGaussianGeneratorsInTheHamiltonOrderOfReducedDiscriminantSixtyFour

import Mathlib

open MetaMathlibExt

example : ∃ g : Fin 64 → ℕ, ((List.finRange 64).map g).sum = 1246 :=
  ⟨_,
    primitive_gaussian_generators_in_the_hamilton_order_of_reduced_discriminant_sixty_four
      |>.2.2.2.2.2.2.2.1⟩
