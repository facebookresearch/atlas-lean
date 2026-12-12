/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.QuinticResidueFibers

open Polynomial

example : ∃ z : AdjoinRoot (((X : (ZMod 5)[X])+3)^2), z ≠ 0 ∧ z^2=0 :=
  quintic_residue_fibers_two_five.2.2.2.2
