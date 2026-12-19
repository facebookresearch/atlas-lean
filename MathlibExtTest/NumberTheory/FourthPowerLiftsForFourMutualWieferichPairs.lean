/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourthPowerLiftsForFourMutualWieferichPairs

import Mathlib

open MetaMathlibExt

example : Nat.Prime 1645333507 :=
  (fourth_power_lifts_for_four_mutual_wieferich_pairs.1 1)
