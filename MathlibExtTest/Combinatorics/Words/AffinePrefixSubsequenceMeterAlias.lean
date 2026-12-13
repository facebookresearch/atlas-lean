/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.AffinePrefixSubsequenceMeterAlias
public meta import MathlibExt.Combinatorics.Words.AffinePrefixSubsequenceMeterAlias

import Mathlib.Tactic
open SubseqMeter
example : valid (fun i => if i=1 then 0 else i) 5 := by
  constructor
  · intro i _; dsimp; split_ifs <;> omega
  · intro i _ j _ pos eq; dsimp at pos eq; split_ifs at pos eq <;> omega

private def geo (q : ℚ) : Nat → ℚ
  | 0 => 1
  | i+1 => 1+q*geo q i

private def stem (q : ℚ) : Nat → ℚ
  | 0 => 1
  | i+1 => (1+q)*geo q i

-- The only proposed ambiguity really occurs at every positive length weight.
example (q : ℚ) (n : Nat) : clock q id (geo q) n ∧
    clock q (fun i => if i=1 then 0 else i) (stem q) n ∧
    ∀ i : Nat, 0 < i → -(1+q)+(1+q)*geo q i = q*stem q i := by
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩,?_⟩
  · rintro (_|i) _
    · simp [geo]
    · simp [geo]; ring
  · rintro (_|_|i) _
    · simp [geo,stem]
    · simp [geo,stem]
    · simp [geo,stem]; ring
  · rintro (_|i) h; · omega
    simp [geo,stem]; ring
