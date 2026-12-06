/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import MathlibExt.Combinatorics.SimpleGraph.HIndexCoreness

/-! # Asynchronous H-index updating converges to coreness -/

@[expose] public section

namespace WantedExt.Biology.AsynchronousHIndexCorenessWanted

/-- **Asynchronous H-index process.** For a finite simple graph `G` and a schedule `σ : ℕ → V`,
`asynchronousHIndex G σ n` is the vector of values after `n` asynchronous updates: it starts
from the degrees, and step `n` replaces only the value at the scheduled vertex `σ n` by the
H-operator (`Finset.hIndex`) applied to the current values of its neighbours. All other
vertices keep their values, so neighbours may have been updated any number of times.

Source: L. Lü, T. Zhou, Q.-M. Zhang and H. E. Stanley, Nature Communications 7 (2016) 10168,
asynchronous updating Eq. (4). -/
noncomputable def asynchronousHIndex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : ℕ → V) : ℕ → V → ℕ
  | 0 => fun i => G.degree i
  | n + 1 => Function.update (asynchronousHIndex G σ n) (σ n)
      ((G.neighborFinset (σ n)).hIndex
        fun j => (asynchronousHIndex G σ n j : ℝ))

/-- **Asynchronous H-index updating converges to coreness (Lü, Zhou, Zhang and Stanley).**
Let `G` be a finite simple graph with `H` the H-operator (`Finset.hIndex`), starting from the
degrees. At each step a schedule `σ` chooses one vertex and replaces its value by `H` applied
to the current values of its neighbours (`asynchronousHIndex`). If every vertex is chosen
infinitely often (as holds almost surely under uniform random choice), then after finitely
many steps the process stabilizes to a state in which no update changes any value, and that
steady state equals the coreness (`SimpleGraph.coreness`) at every vertex. `Fintype V` is the
finiteness hypothesis of the source; `DecidableEq V` and `DecidableRel G.Adj` are decidability
instances with no mathematical content.

Source: L. Lü, T. Zhou, Q.-M. Zhang and H. E. Stanley, "The H-index of a network node and its
relation to degree and coreness", Nature Communications 7 (2016) 10168, Theorem 2 with
asynchronous updating Eq. (4) (proof in Methods, "Proof of Theorem 2"),
https://doi.org/10.1038/ncomms10168, PMCID: PMC4729922. -/
public theorem_wanted asynchronousHIndex_eventually_eq_coreness
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : ℕ → V)
    (hfair : ∀ i, ∃ᶠ n in Filter.atTop, σ n = i) :
    ∃ N, (∀ n ≥ N, asynchronousHIndex G σ n = asynchronousHIndex G σ N) ∧
      (∀ i, (G.neighborFinset i).hIndex
        (fun j => (asynchronousHIndex G σ N j : ℝ)) = asynchronousHIndex G σ N i) ∧
      ∀ i, asynchronousHIndex G σ N i = G.coreness i

end WantedExt.Biology.AsynchronousHIndexCorenessWanted
