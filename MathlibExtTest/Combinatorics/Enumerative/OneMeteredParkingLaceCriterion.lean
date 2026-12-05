/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.OneMeteredParkingLaceCriterion
import Mathlib.Data.Fin.VecNotation

open MetaMathlibExt

-- Spot 2 (zero-based) may begin a lace; the two preferences then occupy different spots.
example : laceDecomposition [2, 1, 1] = [[2], [1, 1]] := by decide
example : IsMeteredParkingFunction 1 (![2, 1, 1] : Fin 3 → Fin 3) := by decide +kernel

-- Continuing the lace with preference 2 would send the third car beyond the street.
example : laceDecomposition [1, 1, 2] = [[1, 1, 2]] := by decide
example : ¬IsMeteredParkingFunction 1 (![1, 1, 2] : Fin 3 → Fin 3) := by decide +kernel
