/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FareyDenominatorPairs

open Farey

example : ∃! t : ℚ × ℚ, IsFareyNeighbor 1 t.1 t.2 ∧ t.1.den = 1 ∧ t.2.den = 1 :=
  (unique_neighbor_den_pair (by decide) (by decide) (by decide) (by decide)).2 (by decide)

#print axioms unique_neighbor_den_pair
