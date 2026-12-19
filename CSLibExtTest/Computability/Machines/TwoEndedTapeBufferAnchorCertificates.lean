/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TwoEndedTapeBufferAnchorCertificates
public meta import CSLibExt.Computability.Machines.TwoEndedTapeBufferAnchorCertificates

import Mathlib.Tactic
open EndBuffers Finset

private def ord : Fin 6 ≃ Fin 6 where
  toFun i := ![2,3,0,4,1,5] i
  invFun i := ![2,4,0,1,3,5] i
  left_inv := by decide
  right_inv := by decide
example : (∀ k : Fin 7, ∃ a, (required a ord k).card ≤ k.val+2) ∧
    (¬∃ a, ∀ k : Fin 7, (required a ord k).card ≤ k.val+2) ∧
    (∀ k : Fin 7, (required 0 ord k).card ≤ k.val+3) := by decide +kernel
