/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ExtremalSetTheory.DyadicChainWidth
public meta import MathlibExt.Combinatorics.ExtremalSetTheory.DyadicChainWidth

open DyadicWidth
#guard (List.range 4).map (fun i => bucket (3*2^i)) == [1,1,1,1]
#guard bucket 15 == 7
example {a b : Nat} (ha : 0 < a) (hb : 0 < b) (le : a ≤ 100) (eq : bucket a = bucket b) :
    a ∣ b ∨ b ∣ a := (chain (n:=50) ha hb le eq).2
