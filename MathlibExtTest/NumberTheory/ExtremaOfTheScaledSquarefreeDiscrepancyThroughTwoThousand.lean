/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ExtremaOfTheScaledSquarefreeDiscrepancyThroughTwoThousand

import Mathlib

open Finset

example : ((Icc 1 380).filter Squarefree).card = 229 :=
  MetaMathlibExt.extrema_of_the_scaled_squarefree_discrepancy_through_two_thousand.2.2.1 (3 : Fin 7)
