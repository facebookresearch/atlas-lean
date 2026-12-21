/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConductorOneFortyFiveDihedralTracesFromAQuartic

import Mathlib

open Polynomial Finset

example : Irreducible (X ^ 4 - X ^ 3 - 3 * X ^ 2 + X + 1 : Polynomial (ZMod 2)) :=
  MetaMathlibExt.conductor_one_forty_five_dihedral_traces_from_a_quartic.2.2.1

example :
    let roots (p : ℕ) := (range p).filter fun x ↦
      (x ^ 4 + x + 1) % p = (x ^ 3 + 3 * x ^ 2) % p
    roots 59 = ∅ ∧ roots 71 = ∅ ∧ roots 109 = {30, 58, 62, 69} ∧
      roots 139 = {89, 103, 112, 114} := by decide +kernel
