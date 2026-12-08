/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1028.lean` (google-deepmind/formal-conjectures, commit
62f56e8e4dab933a720f649721875c478b0ecf1c):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1028
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.ErdosProblem1028LowerBoundMatchHolds

@[expose] public section

open Filter
open scoped Asymptotics

namespace MathlibExt.Combinatorics.ErdosProblem1028Wanted

/-! Source record `FC-ErdosProblem1028`, ported from FormalConjectures
`ErdosProblems/1028.lean` (`def imbalance`, `noncomputable def H`,
`theorem erdos_1028`, `lower_bound`, `upper_bound`, `erdos_spencer`) and
checked against erdosproblems.com/1028. Upstream `≪`/`≫` is restated as
`=O[atTop]` (Vinogradov notation is absent here). The four conjoined
bounds are split into separate targets. -/

/-- The linear lower bound `H n ≥ n / 4` eventually. -/
def linearLowerBound : Prop :=
  ∀ᶠ n : ℕ in atTop, (n : ℝ) / 4 ≤ (H n : ℝ)

/-- The upper bound `H =O n ^ (3 / 2)`. -/
def upperBound : Prop :=
  (fun n => (H n : ℝ)) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)

/--
For $n \ge 1$, a colouring of the pairs of $\{1,\dots,n\}$ is a function $f$ giving each pair
$x < y$ a value $f(x,y) \in \{-1, 1\}$; the imbalance of a set $X \subseteq \{1,\dots,n\}$ under $f$
is $\bigl|\sum_{x,y \in X,\ x<y} f(x,y)\bigr|$. Let $H(n)$ be the minimum, over all colourings $f$,
of the largest imbalance of a subset $X \subseteq \{1,\dots,n\}$. Then $n/4 \le H(n)$ for all
sufficiently large $n$.

Source: this follows from the lower bound $c\,n^{3/2} \le H(n)$ for all sufficiently large $n$ of P.
Erdős and J. Spencer, Imbalances in k-colorations, Networks 1 (1971/72), no. 4, 379–385,
doi:10.1002/net.3230010407, Section 1 and its Theorem (the case k = 2); T. F. Bloom, Erdős Problems,
Problem #1028, https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
-/
public theorem_wanted linearLowerBound_holds : linearLowerBound

/--
For $n \ge 1$, a colouring of the pairs of $\{1,\dots,n\}$ is a function $f$ giving each pair
$x < y$ a value $f(x,y) \in \{-1, 1\}$; the imbalance of a set $X \subseteq \{1,\dots,n\}$ under $f$
is $\bigl|\sum_{x,y \in X,\ x<y} f(x,y)\bigr|$. Let $H(n)$ be the minimum, over all colourings $f$,
of the largest imbalance of a subset $X \subseteq \{1,\dots,n\}$. Then $H(n) = O(n^{3/2})$: there is
a constant $C > 0$ with $H(n) \le C\,n^{3/2}$ for all sufficiently large $n$. This bound is due to
Erdős.

Source: P. Erdős, Ramsey és Van der Waerden tételével kapcsolatos kombinatorikai kérdésekről (On
combinatorial problems concerning a theorem of Ramsey and van der Waerden), Mat. Lapok 14 (1963),
29–37, Theorem II; T. F. Bloom, Erdős Problems, Problem #1028, https://www.erdosproblems.com/1028;
formal-conjectures ErdosProblems/1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
-/
public theorem_wanted upperBound_holds : upperBound

end MathlibExt.Combinatorics.ErdosProblem1028Wanted
