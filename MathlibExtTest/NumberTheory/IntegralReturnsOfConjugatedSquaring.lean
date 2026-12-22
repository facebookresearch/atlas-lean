/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IntegralReturnsOfConjugatedSquaring

import Mathlib

open MetaMathlibExt

example : ∃ s : Finset (ℤ × ℤ), s = {(-1021, -513), (-341, -513), (-171, 1), (509, 1)} :=
  ⟨_, integral_returns_of_conjugated_squaring.2.2.2.2.2.2⟩
