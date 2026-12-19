/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoNormShellsSeparateTheTwentyFourClassNumberOneQuaternionOrderForms

import Mathlib

open MetaMathlibExt

example : ∃ s : Finset (Fin 24 × Fin 24), s.card = 214 :=
  ⟨_,
    two_norm_shells_separate_the_twenty_four_class_number_one_quaternion_order_forms.2.2.1
      (0 : Fin 4)⟩
