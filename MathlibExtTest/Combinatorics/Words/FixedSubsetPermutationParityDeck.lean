/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.FixedSubsetPermutationParityDeck
public meta import MathlibExt.Combinatorics.Words.FixedSubsetPermutationParityDeck

import Mathlib.Tactic
open OrderParity Finset
example : deck (fun _ _ : Fin 4 => 1) (univ : Finset (Fin 4))=0 := by decide
example : deck (reversal (fun i : Fin 6 => (i.val+2)%6)) {0,3,5}=0 := by decide
example : deck (reversal (fun i : Fin 6 => 5-i.val)) {0,3,5}≠0 := by decide
example : deck (reversal (fun i : Fin 6 => 5-i.val)) {0,1,3,5}=0 := by decide
