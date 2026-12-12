/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ProperSignReversalOfTheBinaryNormFormsAtTwoAndThree

open MetaMathlibExt Ideal

example : span {(⟨0, 1⟩ : Zsqrtd 2)} = span {(⟨2, 1⟩ : Zsqrtd 2)} :=
  proper_sign_reversal_of_the_binary_norm_forms_at_two_and_three.2.2.2.1
