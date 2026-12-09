/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PositionalColoredCompositionAvoidTwo
public import MathlibExt.Combinatorics.Enumerative.PositionalColoredCompositionChooseTwo
public import MathlibExt.Combinatorics.Enumerative.PositionalColoredCompositionOddTernary
public import MathlibExt.Combinatorics.Enumerative.PositionalColoredCompositionRuns
public import MathlibExt.Combinatorics.Enumerative.PositionalColoredCompositionTernary
public import MathlibExt.Combinatorics.Enumerative.PositionalColoredSeparablePermutations
public import Mathlib.Data.Set.Card

/-!
# Positional colored compositions (statements)

Results from Andrew Li and Hua Wang, *Combinatorics of Positional Colored
Compositions*, INTEGERS 26 (2026), Article A49. In an `(m, k)`-`n`-colored composition the
parts at positions `≡ k (mod m)` (positions counted from `1`) carry a color from `1` to the part,
the other parts are uncolored; `c_{m,k}(ℓ)` is `positionalColoredCompositionCount m k ℓ`. EVEN
colored compositions are the case `(2, 0)` (count `e(ℓ)`) and ODD colored compositions the
case `(2, 1)` (count `o(ℓ)`). Ternary and binary strings are lists over `Fin 3` and `Bool`; a
string avoids `01` and `12` when neither occurs as a contiguous factor (`List.IsInfix`).
-/
