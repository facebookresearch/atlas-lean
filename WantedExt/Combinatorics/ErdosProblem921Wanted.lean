/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/921.lean` (google-deepmind/formal-conjectures, commit
b82b08faa9006484021c12005ab41287fb2ffb69):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 921
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Circumference
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Fin.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter

namespace MathlibExt.Combinatorics.ErdosProblem921Wanted

/-! Source record `FC-ErdosProblem921`, ported from FormalConjectures
`ErdosProblems/921.lean` (`theorem erdos_921`) and checked against
erdosproblems.com/921. The upstream `answer(True)` is dropped; the
right-hand side is stated directly. Cycle-length sets use the shared
`SimpleGraph.cycleLengths` / `SimpleGraph.oddCycleLengths` API from
`MathlibExt.Combinatorics.SimpleGraph.Circumference`.
Status: resolved true (Kierstead–Szemerédi–Trotter [KST84]). -/

/-- For `k ≥ 4`, `f_k(n) ≍ n ^ (1 / (k - 2))`: the two-sided eventually
statement with constants `c₁ c₂`. -/
def conjecture : Prop :=
  ∀ (k : ℕ), 4 ≤ k →
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      (∀ᶠ (n : ℕ) in atTop,
        (∃ (G : SimpleGraph (Fin n)),
          G.chromaticNumber = (k : ℕ∞) ∧
          ∀ l ∈ G.oddCycleLengths, c₁ * (n : ℝ) ^ (1 / ((k : ℝ) - 2)) < (l : ℝ))) ∧
      (∀ᶠ (n : ℕ) in atTop,
        ∀ (G : SimpleGraph (Fin n)),
          G.chromaticNumber = (k : ℕ∞) →
          ∃ l ∈ G.oddCycleLengths, (l : ℝ) ≤ c₂ * (n : ℝ) ^ (1 / ((k : ℝ) - 2)))

/--
Resolved true: Holds. erdosproblems.com/921 records that Kierstead-Szemeredi-Trotter (1984)
proved f_k(n) is Theta(n^{1/(k-2)}) for all k>=4. The encoding gives both bounds as eventual
statements with constants: some k-chromatic n-vertex graph with all odd cycles longer than c1
n^{1/(k-2)}, and every k-chromatic n-vertex graph has an odd cycle of length <= c2 n^{1/(k-2)}.
That is equivalent to f_k(n) asymp n^{1/(k-2)} up to constants (chi=k>=4 forces an odd cycle).
Identical to upstream, which links a Lean proof. This records external mathematics; no external
Lean proof was replayed or imported by this migration. Source: Erdos Problems #921,
https://www.erdosproblems.com/921; H. A. Kierstead, E. Szemeredi, W. T. Trotter, On coloring
graphs with locally small chromatic number, Combinatorica 4 (1984) 183-185,
https://www.erdosproblems.com/latex/921; formal-conjectures erdos_921,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/921.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem921`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.ErdosProblem921Wanted
