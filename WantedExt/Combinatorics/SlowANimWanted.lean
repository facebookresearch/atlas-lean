/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.GameTheory.SlowANim
public import MathlibExt.GameTheory.SlowANimAllButOne
public import MathlibExt.GameTheory.SlowANimAllOrAllButOne
public import MathlibExt.GameTheory.SlowANimEvenParity
public import MathlibExt.GameTheory.SlowANimGeneralReduction
public import MathlibExt.GameTheory.SlowANimParity
public import MathlibExt.GameTheory.SlowANimReducedMin
public import MathlibExt.GameTheory.SlowANimReductionCap
public import MathlibExt.GameTheory.SlowANimReducedOptions
public import MathlibExt.GameTheory.SlowANimReductionOutcome
public import MathlibExt.GameTheory.SlowANimThreeStacks
public import MathlibExt.Combinatorics.SlowANimIsPPositionSetExtend
public import MathlibExt.GameTheory.SlowANimFourStacks
public import MathlibExt.GameTheory.SlowANimFiveStacks
public import MathlibExt.GameTheory.SlowANimPlayableGraph

/-!
# P-positions of Slow`A`-Nim

This module states nothing of its own: it re-exports the modules of `MathlibExt` that prove
results of Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3 (arXiv:2404.06608v3).

`SN(n, A)` is played on `n` stacks (a position is `p : Fin n → ℕ`); a move selects a nonempty
set `S` of `|S| ∈ A` nonempty stacks and removes exactly one token from each. The paper takes
`A ⊆ {1, …, n}`. P-positions are the existing `MetaMathlibExt.SpragueGrundy.IsP` of the game
`slowANimGame n A`. The paper writes positions in canonical (non-decreasing) form; in the modules
re-exported here, stacks are labelled and canonical form is imposed only where a statement refers
to it (Theorem 3).
-/

namespace MetaMathlibExt

@[expose] public section


end

end MetaMathlibExt
