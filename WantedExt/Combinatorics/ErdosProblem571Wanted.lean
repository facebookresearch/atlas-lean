/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/571.lean` (google-deepmind/formal-conjectures, commit
c892fcbc758f2d978f0f66dbad124bd454b2d619):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 571
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter SimpleGraph

namespace MathlibExt.Combinatorics.ErdosProblem571Wanted

/-! Source record `FC-ErdosProblem571`, ported from FormalConjectures
`ErdosProblems/571.lean` (`theorem erdos_571`) and checked against
erdosproblems.com/571. `extremalNumber` and `IsBipartite` are Mathlib's. The
statement is given as stated. The maintained Erdős Problems source marks
Problem 571 PROVED (LEAN) and includes Thomas Bloom's 3 September 2026 proof
exposition, so the external status is recorded as resolved_true. Bukh and
Conlon's earlier method covers finite families only. -/

/-- Every rational `α ∈ [1,2)` is a bipartite extremal exponent. -/
def conjecture : Prop :=
  ∀ α : ℚ, 1 ≤ α → α < 2 →
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ))

/--
Claimed to hold (unrefereed): Lean target is identical to the theorem erdos_571 proved (0 sorry, axioms
propext/choice/Quot.sound per its #print) in the pinned external Lean file;
erdosproblems.com/571 marks it proved (Lean) and links the exposition arXiv:2610.18713 (Conlon,
Janzer, Jiang, Kim, Lee, Liu, Longbrake, Yepremyan) proving every rational r in [1,2] is a Turan
exponent. Lean range [1,2) is inside; for r<2 the graph is bipartite. Polarity is claimed to hold. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: D. Conlon et al., A proof of the rational exponents conjecture, arXiv:2610.18713,
https://arxiv.org/abs/2610.18713; An explanation of the proof of Erdos Problem 571 (site
exposition), https://www.erdosproblems.com/static/571-proof.pdf; Jayyhk/erdos-lean,
Erdos571.lean at 2f055a7,
https://github.com/Jayyhk/erdos-lean/blob/2f055a777231a73a305b379e993c37f00ed5a66b/problems/571/Erdos571.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem571`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.ErdosProblem571Wanted
