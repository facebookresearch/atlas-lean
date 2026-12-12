/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RelabelProofTable
meta import MathlibExt.Complexity.RelabelProofTable

open ComplexityTheory.RelabelProof

private abbrev M := Fin 3 → Fin 3 → Bool
private def emptyM : M := fun _ _ ↦ false
private def arrow : M := fun i j ↦ i == 0 && j == 1
private def hasEdge (a : M) := decide (∃ i j, a i j = true)

-- A genuinely isomorphism-invariant proof table separates an empty graph from a single edge.
#guard (List.finRange 8).all fun c ↦ fairCheck emptyM arrow hasEdge true c &&
  fairCheck emptyM arrow hasEdge false c
-- A valid code queries the table; the two excess codes must not silently wrap modulo six.
#guard !(fairCheck arrow arrow (fun _ ↦ false) true 5)
#guard fairCheck arrow arrow (fun _ ↦ false) true 6
#guard fairCheck arrow arrow (fun _ ↦ false) true 7
-- Both inputs have the same isomorphism class. A non-invariant table still wins precisely
-- ten of the sixteen fair selector/code pairs, counting the always-accepted unused codes.
private def localScore (c : Fin 8) :=
  (fairCheck arrow (fun i j ↦ i == 1 && j == 0) (fun a ↦ a 0 1) true c).toNat +
  (fairCheck arrow (fun i j ↦ i == 1 && j == 0) (fun a ↦ a 0 1) false c).toNat
#guard ((List.finRange 8).map localScore).sum = 10
