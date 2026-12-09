/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.WellFounded

public section

namespace WantedExt.ComputerScience.FiniteUnionNoTransitiveChain

/-- **No infinite transitive chains in a finite union of well-founded relations.** Let
$T_1, \dots, T_k$ be well-founded relations on $S$ and $T = T_1 \cup \dots \cup T_k$.
Then there is no infinite sequence $s_0, s_1, \dots$ in $S$ with $(s_i, s_j) \in T$ for
all $i < j$. Each relation is swapped in `WellFounded` because Lean excludes chains with
the later term as the first argument. This is the Ramsey step that turns a disjunctively
well-founded transition invariant into a termination proof.

Sources: S. Berardi, P. Oliva and S. Steila, "Proving termination of programs having
transition invariants of height ω", _Proceedings of the 15th Italian Conference on
Theoretical Computer Science (ICTCS 2014)_, CEUR Workshop Proceedings 1231, 2014,
pp. 237–240, https://ceur-ws.org/Vol-1231/short1.pdf, §3; R. Diestel, _Graph Theory_,
5th edition, Graduate Texts in Mathematics 173, Springer, 2017, §9.1, Theorem 9.1.2. -/
public theorem_wanted no_infinite_transitive_chain_of_finite_union_wellFounded
    {S : Type*} (k : ℕ) (T : Fin k → S → S → Prop)
    (hT : ∀ l, WellFounded (Function.swap (T l))) :
    ¬ ∃ s : ℕ → S, ∀ i j : ℕ, i < j → ∃ l, T l (s i) (s j)

end WantedExt.ComputerScience.FiniteUnionNoTransitiveChain
