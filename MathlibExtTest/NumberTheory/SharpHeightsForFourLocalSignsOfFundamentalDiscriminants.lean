/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SharpHeightsForFourLocalSignsOfFundamentalDiscriminants

import Mathlib

open MetaMathlibExt

example : ∃ s : Finset (Fin 81), s.card = 16 :=
  ⟨_, sharp_heights_for_four_local_signs_of_fundamental_discriminants.2.1⟩
