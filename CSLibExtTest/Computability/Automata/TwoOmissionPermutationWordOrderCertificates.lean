/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.TwoOmissionPermutationWordOrderCertificates
public meta import CSLibExt.Computability.Automata.TwoOmissionPermutationWordOrderCertificates

import Mathlib.Tactic
open OmitOrder Equiv

private def action (i : Bool) : Perm (Fin 3) := if i then swap 0 1 else swap 1 2
example : pairRead action (fun i => if i then 1 else 0) false true ≠
    pairRead action (fun i => if i then 0 else 1) false true := by decide
