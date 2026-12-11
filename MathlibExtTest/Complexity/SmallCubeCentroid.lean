/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SmallCubeCentroid
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (A : Finset (BoolCube 3)) (h : A.Nonempty) := small_cube_centroid A h
