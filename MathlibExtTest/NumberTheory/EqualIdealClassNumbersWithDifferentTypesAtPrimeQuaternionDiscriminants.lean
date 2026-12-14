/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.NumberTheory.EqualIdealClassNumbersWithDifferentTypesAtPrimeQuaternionDiscriminants

import Mathlib

open MetaMathlibExt

example : ∃ s : Finset (Fin 34 × Fin 34), s.card = 21 :=
  ⟨_, equal_ideal_class_numbers_with_different_types_at_prime_quaternion_discriminants.2.2.1⟩
