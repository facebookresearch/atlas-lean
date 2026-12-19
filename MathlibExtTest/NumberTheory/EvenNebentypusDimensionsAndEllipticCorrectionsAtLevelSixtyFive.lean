/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenNebentypusDimensionsAndEllipticCorrectionsAtLevelSixtyFive

import Mathlib

open Finset

example : (univ.filter (fun z : Fin 4 × Fin 12 ↦ (z.1.val + z.2.val) % 2 = 0)).card = 24 :=
  MetaMathlibExt.even_nebentypus_dimensions_and_elliptic_corrections_at_level_sixty_five.1
