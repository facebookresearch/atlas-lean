/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshCoefficientLatticeDiamond
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example := (walsh_coefficient_lattice_diamond (∅ : Finset (Fin 2)) {0} (by decide) (1/2) (1/2)).1
