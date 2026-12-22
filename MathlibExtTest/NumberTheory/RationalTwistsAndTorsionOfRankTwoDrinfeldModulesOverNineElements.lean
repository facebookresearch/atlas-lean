/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalTwistsAndTorsionOfRankTwoDrinfeldModulesOverNineElements

import Mathlib

open MetaMathlibExt

example (K : Type) [Field K] [Fintype K] [DecidableEq K] (h : Fintype.card K = 9) :=
  rational_twists_and_torsion_of_rank_two_drinfeld_modules_over_nine_elements K h
