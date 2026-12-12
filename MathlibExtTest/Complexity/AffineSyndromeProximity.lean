/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AffineSyndromeProximity
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} [NeZero n] (S : Finset (Fin n)) :=
  (affine_syndrome_proximity (h := 0) (fun i => i.elim0) (fun i => i.elim0)).1 S
    (fun i => i.elim0)
