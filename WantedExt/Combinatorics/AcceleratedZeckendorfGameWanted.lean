/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.AcceleratedZeckendorfGame
public import MathlibExt.Combinatorics.AcceleratedZeckendorfGameAccelZeckGameLowerBound
public import MathlibExt.Combinatorics.AcceleratedZeckendorfGameFibonacci
public import MathlibExt.Combinatorics.AcceleratedZeckendorfGameTermination

/-!
# The Accelerated Zeckendorf Game

Statements from D. Garcia-Fernandezsesma, S. J. Miller, T. Rascon, R. Vandegrift and
A. Yamin, *The Accelerated Zeckendorf Game*, The Fibonacci Quarterly 62 (2024), no. 1.

The paper indexes the Fibonacci numbers as `F_1 = 1`, `F_2 = 2`, `F_{i+1} = F_i + F_{i-1}`, so
its `F_i` is Mathlib's `Nat.fib (i + 1)` (also for the conventions `F_0 = 1`, `F_{-1} = 0` of
Lemma 2.2). A game state is a finitely supported count `s : ℕ →₀ ℕ`, `s i` being the number of
copies of `F_i` (`i ≥ 1`); the game on `n` starts at `Finsupp.single 1 n`. For `n ≥ 1` the
index `k` of the largest term of the Zeckendorf decomposition of `n` is
`Nat.greatestFib n - 1`, so the paper's `k - 1` is `Nat.greatestFib n - 2`.

Losing states are defined inductively (a state is losing when every move leads to a state
with a move to a losing state). The repository's `SpragueGrundy.ImpartialGame` is not used
because building one requires a proved termination rank, which is part of Theorem 1.3.
-/

namespace MetaMathlibExt

@[expose] public section

end

end MetaMathlibExt
