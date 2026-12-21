/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NineRationalEnclosuresOnTheSecondDickmanInterval

import Mathlib

open MetaMathlibExt

example (ρ : ℝ → ℝ) (h : Real.IsDickmanDeBruijn ρ) :=
  nine_rational_enclosures_on_the_second_dickman_interval ρ h 8
