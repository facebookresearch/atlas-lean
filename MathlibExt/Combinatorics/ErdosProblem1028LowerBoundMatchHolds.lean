/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ErdosProblem1028ThetaGrowthHolds

/-!
# The matching lower bound for Erdős Problem 1028

This module defines `lowerBoundMatch` and proves `lowerBoundMatch_holds`: it is the lower half of
the growth `H(n) = Θ(n ^ (3 / 2))` proved as `thetaGrowth_holds`.

Source: Erdos Problems #1028 (T. F. Bloom), accessed 2026-11-26,
https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
-/

@[expose] public section

open Filter
open scoped Asymptotics

namespace MathlibExt.Combinatorics.ErdosProblem1028Wanted

/-- **Matching lower bound on the minimal largest imbalance of a two-colouring, as a statement.**
For $n \ge 1$, let $H(n)$ be the minimum, over all colourings $f$ of the pairs $x < y$ of
$\{1,\dots,n\}$ with values $f(x,y) \in \{-1, 1\}$, of the largest imbalance
$\bigl|\sum_{x,y \in X,\ x<y} f(x,y)\bigr|$ of a subset $X \subseteq \{1,\dots,n\}$.
The statement is that $n^{3/2} = O(H(n))$ as $n \to \infty$: there is a constant $C$ with
$n^{3/2} \le C\,H(n)$ for all sufficiently large $n$.

This page records the statement as a proposition. Its resolution: [Lower Bound Match
holds](lower-bound-match-holds.md). -/
def lowerBoundMatch : Prop :=
  (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) =O[atTop]
    (fun n => (H n : ℝ))

/--
For $n \ge 1$, a colouring of the pairs of $\{1,\dots,n\}$ is a function $f$ giving each pair
$x < y$ a value $f(x,y) \in \{-1, 1\}$; the imbalance of a set $X \subseteq \{1,\dots,n\}$ under $f$
is $\bigl|\sum_{x,y \in X,\ x<y} f(x,y)\bigr|$. Let $H(n)$ be the minimum, over all colourings $f$,
of the largest imbalance of a subset $X \subseteq \{1,\dots,n\}$. Then $n^{3/2} = O(H(n))$: there is
a constant $c > 0$ with $c\,n^{3/2} \le H(n)$ for all sufficiently large $n$. This bound is due to
Erdős and Spencer.

Source: P. Erdős and J. Spencer, Imbalances in k-colorations, Networks 1 (1971/72), no. 4, 379–385,
doi:10.1002/net.3230010407, Section 1 and its Theorem (the case k = 2); T. F. Bloom, Erdős Problems,
Problem #1028, https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
-/
public theorem lowerBoundMatch_holds : lowerBoundMatch :=
  thetaGrowth_holds.isBigO_symm

end MathlibExt.Combinatorics.ErdosProblem1028Wanted
