/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.SelfDualBinaryCode

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode

-- In particular there is no self-dual binary code of odd length.
example (C : LinearCode (ZMod 2) (Fin 5)) (h : dual C = C) : False := by
  have hd := (selfDual_binary_parameters C h).2.1
  rw [Fintype.card_fin] at hd
  omega
