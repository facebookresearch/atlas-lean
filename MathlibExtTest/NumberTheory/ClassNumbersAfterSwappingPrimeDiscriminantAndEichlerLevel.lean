/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassNumbersAfterSwappingPrimeDiscriminantAndEichlerLevel

import Mathlib

open MetaMathlibExt

example : ∃ s : Finset (Fin 95 × Fin 95), s.card = 78 :=
  ⟨_,
    when_interchanging_prime_discriminant_and_prime_eichler_level_preserves_the_class_number
      |>.2.2.2.1⟩
