/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/904.lean` (google-deepmind/formal-conjectures, commit
4e69891d4cf600e72107fb8a41927fa323465f5d):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 904
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosProblem904Wanted

/-! Source record `FC-ErdosProblem904`, ported from FormalConjectures
`ErdosProblems/904.lean` and checked against erdosproblems.com/904.
The upstream `answer(True)` is dropped. Status: resolved true externally by
Bollobás and Nikiforov [BoNi05]. This module states the result but does not
prove it; a pinned external Lean proof is linked in the registry. -/

/-- The fixed number of vertices `n` of the graph. -/
abbrev n (V : Type*) [Fintype V] : ℕ := Fintype.card V

/-- The Turán number: edges of the Turán graph `T(n, r)`. -/
abbrev turanNumber (n r : ℕ) : ℕ := (SimpleGraph.turanGraph n r).edgeFinset.card

/-- Dense graphs hold high-degree `r`-cliques. -/
def conjecture : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (_hr : r ∈ Set.Icc 2 (n V)) (_hm : turanNumber (n V) r ≤ G.edgeFinset.card),
    ∃ s, G.IsNClique r s ∧ 2 * r * G.edgeFinset.card ≤ n V * ∑ v ∈ s, G.degree v

/--
Resolved true: Bollobas-Nikiforov (EJC 12 (2005) N21) abstract: for every r>=2, if m>=t_r(n)
then some r-clique has degree sum >= 2rm/n. Lean uses Mathlib turanGraph n r (r parts, so
t_r(n)) and r in [2,n] (r>n is forced out since T(n,r)=K_n has no r-clique). The pinned plby
Lean file proves erdos904 for r in [1,n], which implies the local target. Polarity holds; data
targets n and turanNumber move as definitions. This records external mathematics; no external
Lean proof was replayed or imported by this migration. Source: B. Bollobas and V. Nikiforov, The
Sum of Degrees in Cliques, Electron. J. Combin. 12 (2005) N21, https://doi.org/10.37236/1988;
plby/lean-proofs Erdos904.lean at 8822f7d,
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/v4.29.1/ErdosProblems/Erdos904.lean;
Erdos Problems #904, https://www.erdosproblems.com/904. Moved from
`OpenConjectures/Combinatorics/ErdosProblem904`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.ErdosProblem904Wanted
