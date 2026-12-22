/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SimultaneousReductionOfTheDiscriminantSixUnitsAtFiveAndSeven

import Mathlib

open MetaMathlibExt

example : (Finset.univ.filter (fun a : Matrix (Fin 2) (Fin 2) (ZMod 5) ↦ a.det = 1)).card =
    120 :=
  simultaneous_reduction_of_the_discriminant_six_units_at_five_and_seven.2.2.2.2.2.2.1
