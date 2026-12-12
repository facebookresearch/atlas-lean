/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NonnotableCoordinateMoment
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (a : Finset (Fin 3) → ℝ) (i : Fin 3) (small : (∑ S with i ∈ S, a S ^ 2) ≤ 1/8) :=
  nonnotable_coordinate_moment a i (1/8) small
