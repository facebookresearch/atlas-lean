/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/92.lean` (google-deepmind/formal-conjectures, commit
bcc513da238ecb22dcbd9063aebecc08b5d6b8a6):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 92
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Lattice.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

open Asymptotics Filter

namespace MathlibExt.Geometry.ErdosProblem92Wanted

/-! Source record `FC-ErdosProblem92`, ported from FormalConjectures
`ErdosProblems/92.lean` (the equidistance toolkit with its boundedness
proof, and the two weak/strong variants) and checked against
erdosproblems.com/92. `ℝ²` is written `EuclideanSpace ℝ (Fin 2)` (the
notation is absent from this Mathlib pin); `dist`, `=o`, and `Real.log`
are Mathlib's. The historical positive propositions are preserved as
`conjectureWeak`/`conjectureStrong`; their negations are the
unregistered companion `disprovedForm`. -/

open Classical in
/-- Most points of `points` on one circle about `x`. -/
noncomputable def maxEquidistantPointsAt
    (x : EuclideanSpace ℝ (Fin 2)) (points : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  letI otherPoints := points.erase x
  letI distances := otherPoints.image (dist x)
  sSup (distances.image fun d ↦ (otherPoints.filter fun p ↦ dist x p = d).card)

/-- Every point sees at least `k` equidistant others. -/
def hasMinEquidistantProperty (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  A.Nonempty ∧ ∀ x ∈ A, k ≤ maxEquidistantPointsAt x A

/-- Attainable equidistance values for `n`-point sets. -/
@[nolint defsWithUnderscore]
noncomputable def possible_f_values (n : ℕ) : Set ℕ :=
  {k | ∃ (points : Finset (EuclideanSpace ℝ (Fin 2))) (_ : points.card = n),
    hasMinEquidistantProperty k points}

/-- Maximal equidistance number for `n` planar points. -/
noncomputable def f (n : ℕ) : ℕ := sSup <| possible_f_values n

/--
Erdős Problem 92 asks whether $f(n)\leq n^{o(1)}$, where $f(n)$ is the largest number such that some
set $A$ of $n$ points in the plane has at least $f(n)$ points of $A$ equidistant from each $x\in A$.
It is posed in Erdős Problems, Problem 92 (erdosproblems.com/92), which reports (as of 28
November 2026) that “the recent disproof of [90] also disproves this”, Problem 90 citing a paper by
W. Sawin (arXiv:2605.20579, unrefereed).
-/
def conjectureWeak : Prop :=
  ∃ o : ℕ → ℝ,
    o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ n, (f n : ℝ) ≤ n ^ (o n)

/--
The strong form of Erdős Problem 92 asks whether even $f(n)<n^{O(1/\log\log n)}$, where $f(n)$ is
the largest number such that some set $A$ of $n$ points in the plane has at least $f(n)$ points of
$A$ equidistant from each $x\in A$. It is posed in Erdős Problems, Problem 92
(erdosproblems.com/92), which reports (as of 28 November 2026) that “the recent disproof of [90]
also disproves this”, Problem 90 citing a paper by W. Sawin (arXiv:2605.20579, unrefereed).
-/
def conjectureStrong : Prop :=
  ∃ c > 0, ∀ᶠ n in atTop, (f n : ℝ) ≤ n ^ (c / (n : ℝ).log.log)

/-- Neither variant holds: the conjunction of the negations of `conjectureWeak` and `conjectureStrong`. -/
def disprovedForm : Prop := ¬ conjectureWeak ∧ ¬ conjectureStrong

/--
**Negation of the weak form of Erdős Problem 92, as a statement.** This is the negation of
`conjectureWeak`: there is no function $o \colon \mathbb{N} \to \mathbb{R}$ with $o(n) \to 0$ such
that $f(n) \le n^{o(n)}$ for every $n$, where $f(n)$ is the largest number such that some set $A$ of
$n$ points in the plane has at least $f(n)$ points of $A$ equidistant from each $x\in A$.

As of 7 December 2026, the question that this negation answers is posed in Erdős Problems, Problem
92 (erdosproblems.com/92), which reports (as of 28 November 2026) that the conjecture is “a stronger
form of the unit distance conjecture (see [90]). As such the recent disproof of [90] also disproves
this”, Problem 90 citing a paper by W. Sawin (arXiv:2605.20579v1, unrefereed). This Lean statement
is not settled by the sources quoted here.

Source: Erdős Problems #92, https://www.erdosproblems.com/92; W. Sawin, An explicit lower bound for
the unit distance problem, arXiv:2605.20579v1 (2026, unrefereed),
https://arxiv.org/abs/2605.20579v1; Alon, Bloom, Gowers, Litt, Sawin, Shankar, Tsimerman, Wang,
Wood, Remarks on the disproof of the unit distance conjecture, arXiv:2605.20695v1 (2026,
unrefereed), https://arxiv.org/abs/2605.20695v1.
-/
public theorem_wanted conjectureWeak_refuted : ¬ conjectureWeak

/--
**Negation of the strong form of Erdős Problem 92, as a statement.** This is the negation of
`conjectureStrong`: for every $c > 0$ there are infinitely many $n$ with $f(n) > n^{c/\log\log n}$,
where $f(n)$ is the largest number such that some set $A$ of $n$ points in the plane has at least
$f(n)$ points of $A$ equidistant from each $x\in A$.

As of 7 December 2026, the question that this negation answers is posed in Erdős Problems, Problem
92 (erdosproblems.com/92), which reports (as of 28 November 2026) that the conjecture is “a stronger
form of the unit distance conjecture (see [90]). As such the recent disproof of [90] also disproves
this”, Problem 90 citing a paper by W. Sawin (arXiv:2605.20579v1, unrefereed). This Lean statement
is not settled by the sources quoted here.

Source: Erdős Problems #92, https://www.erdosproblems.com/92; W. Sawin, An explicit lower bound for
the unit distance problem, arXiv:2605.20579v1 (2026, unrefereed),
https://arxiv.org/abs/2605.20579v1; Alon, Bloom, Gowers, Litt, Sawin, Shankar, Tsimerman, Wang,
Wood, Remarks on the disproof of the unit distance conjecture, arXiv:2605.20695v1 (2026,
unrefereed), https://arxiv.org/abs/2605.20695v1.
-/
public theorem_wanted conjectureStrong_refuted : ¬ conjectureStrong

end MathlibExt.Geometry.ErdosProblem92Wanted
