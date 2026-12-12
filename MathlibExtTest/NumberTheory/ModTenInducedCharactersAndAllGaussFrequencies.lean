/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModTenInducedCharactersAndAllGaussFrequencies

open MetaMathlibExt DirichletCharacter

example (χ : DirichletCharacter ℂ 5) (h : χ ≠ 1) :
    ‖gaussSum (changeLevel (by decide : 5 ∣ 10) χ) ZMod.stdAddChar‖ = Real.sqrt 5 :=
  (mod_ten_induced_characters_and_all_gauss_frequencies.2 χ).2.2 h
