/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.PCP.TwoProverGame
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.ParallelRepetitionWanted

open Cslib.Complexity.PCP

/-- **Parallel repetition of a two-prover game.** The $n$-fold _parallel repetition_ $G^{n}$
of a two-prover game $G = (X, Y, A, B, \mu, V)$ is the game with questions $X^n, Y^n$,
answers $A^n, B^n$, question distribution $\mu^{\otimes n}$ (independent coordinates) and
predicate $V^{n}(\vec x, \vec y, \vec a, \vec b) = \prod_{j=1}^n V(x_j, y_j, a_j, b_j)$.
Strategies of $G^n$ are arbitrary maps $X^n \to A^n$ and $Y^n \to B^n$, so one coordinate's
answer may depend on all questions. Playing an optimal strategy of $G$ independently in each
coordinate gives $\mathrm{val}(G^n) \ge \mathrm{val}(G)^n$. Here $X, Y, A, B$ are finite, and
$A, B$ are nonempty. In Lean this is the game with questions `Fin n → X` and `Fin n → Y`,
answers `Fin n → A` and `Fin n → B`, question law with independent coordinates, referee
predicate accepting exactly when every coordinate accepts, and value at least the $n$th power
of the original value, by `TwoProverGame.successProb` and `TwoProverGame.value`.

Sources: T. Holenstein, "Parallel Repetition: Simplifications and the No-Signaling Case",
Theory of Computing 5, 2009. R. Raz, "A Parallel Repetition Theorem",
SIAM Journal on Computing 27(3), 1998. -/
public def_wanted parallelRepetition {X Y A B : Type*} [Finite X] [Finite Y] [Finite A]
    [Finite B] [Nonempty A] [Nonempty B] (G : TwoProverGame X Y A B) (n : ℕ) :
    { G' : TwoProverGame (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) //
      (∀ q : (Fin n → X) × (Fin n → Y),
        G'.questionLaw q = ∏ j, G.questionLaw (q.1 j, q.2 j)) ∧
      (∀ xs ys as bs,
        (G'.accept xs ys as bs = true) ↔
          ∀ j, G.accept (xs j) (ys j) (as j) (bs j) = true) ∧
      G'.value ≥ G.value ^ n }

end Cslib.ParallelRepetitionWanted
