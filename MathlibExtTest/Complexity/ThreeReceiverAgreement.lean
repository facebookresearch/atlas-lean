/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeReceiverAgreement
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example := (three_receiver_agreement (n := 3) 0 (1/2) (by constructor <;> norm_num)).2.2.1

example := (three_receiver_agreement (n := 3) 0 (1/2) (by constructor <;> norm_num)).2.2.2
