/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1048.lean` (google-deepmind/formal-conjectures, commit
1743add1b050bbae87257794a29f68ad2d7d6df8):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1048
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter Polynomial

namespace MathlibExt.Analysis.ErdosProblem1048Wanted

/-! Source record `FC-ErdosProblem1048`, ported from FormalConjectures
`ErdosProblems/1048.lean` (`theorem erdos_1048` and its six variants)
and checked against erdosproblems.com/1048. `levelSet` (cf. Erdos1043,
same repository) is inlined. Erdős Problems, Problem #1048, records that
"Pommerenke [Po61] proved the answer is no for $r>1$" and, for $0<r\leq 1$,
that "the answer is yes, as also shown by Pommerenke [Po61]". The historical
positive large-diameter claim is preserved as `conjecture`; its negation is
the unregistered companion `disprovedConjecture`. The examples and bounds that
source attributes to Pommerenke are the targets below. -/

/-- The sublevel set `{z : |f(z)| ≤ 1}` (cf. Erdos1043, inlined). -/
def levelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ ≤ 1}

/-- The strict sublevel set `{z : |f(z)| < 1}`. -/
def openLevelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ < 1}

/-- The historical large-diameter component claim. -/
def conjecture : Prop :=
  ∀ (r : ℝ) (f : ℂ[X]), 0 < r → r < 2 → f.Monic → f.degree ≥ 1 →
    (∀ z ∈ f.roots, ‖z‖ ≤ r) →
    ∃ z ∈ openLevelSet f, ENNReal.ofReal (2 - r) <
      Metric.ediam (connectedComponentIn (openLevelSet f) z)

/-- Its disproof (companion). -/
def disprovedConjecture : Prop := ¬ conjecture

/-- **Sublevel sets of zⁿ - rⁿ have n components.**
The statement that, for every real $r > 1$ and every natural number $n \ge 1$, the closed sublevel
set $\{ z \in \mathbb{C} : |z^n - r^n| \le 1 \}$ has exactly $n$ connected components.

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, for $r > 1$ and $f(z) = z^n - r^n$,
the set $\{ z : |f(z)| \le 1 \}$ has $n$ connected components, all with diameter tending to $0$
as $n \to \infty$. -/
def componentCount : Prop :=
  ∀ (r : ℝ) (_hr : 1 < r) (n : ℕ) (_hn : 1 ≤ n)
    (f : ℂ[X]) (_hf : f = (X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)),
    {C : Set ℂ | ∃ z ∈ levelSet f, C = connectedComponentIn (levelSet f) z}.ncard = n

/-- **Components of sublevel sets of zⁿ - rⁿ shrink.**
The statement that, for every real $r > 1$ and every $\varepsilon > 0$, for all sufficiently large
natural numbers $n$, every connected component of $\{ z \in \mathbb{C} : |z^n - r^n| \le 1 \}$ has
diameter less than $\varepsilon$. Diameters are taken in $[0, \infty]$.

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, for $r > 1$ and $f(z) = z^n - r^n$,
the set $\{ z : |f(z)| \le 1 \}$ has $n$ connected components, all with diameter tending to $0$
as $n \to \infty$. -/
def smallDiameter : Prop :=
  ∀ (r : ℝ) (_hr : 1 < r) (ε : ℝ) (_hε : 0 < ε),
    ∀ᶠ n : ℕ in atTop, ∀ f : ℂ[X], f = (X : ℂ[X]) ^ n - C ((r : ℂ) ^ n) →
      ∀ z ∈ levelSet f,
        Metric.ediam (connectedComponentIn (levelSet f) z) < ENNReal.ofReal ε

/-- **Large sublevel component when all roots lie in a disc of radius at most 1.**
The statement that, for every real $r$ with $0 < r \le 1$ and every monic polynomial
$f \in \mathbb{C}[X]$ of degree at least $1$ all of whose roots $z$ satisfy $|z| \le r$, some
connected component of the strict sublevel set $\{ z \in \mathbb{C} : |f(z)| < 1 \}$ has diameter
strictly greater than $2 - r$. Diameters are taken in $[0, \infty]$.

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, when $0 < r \le 1$, the set
$\{ z : |f(z)| < 1 \}$ has a connected component of diameter greater than $2 - r$. -/
def positiveLeOne : Prop :=
  ∀ (r : ℝ) (_hr₀ : 0 < r) (_hr₁ : r ≤ 1) (f : ℂ[X])
    (_hmonic : f.Monic) (_hdeg : f.degree ≥ 1) (_hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r),
    ∃ z ∈ openLevelSet f, ENNReal.ofReal (2 - r) <
      Metric.ediam (connectedComponentIn (openLevelSet f) z)

/-- The statement that for `0 ≤ r ≤ 1 / 2`, every monic polynomial of positive degree whose roots
`z` all satisfy `‖z‖ ≤ r` has the component containing `0` of its closed unit sublevel set of
diameter at least `2`. -/
def positiveLeHalf : Prop :=
  ∀ (r : ℝ) (_hr₀ : 0 ≤ r) (_hr₁ : r ≤ 1 / 2) (f : ℂ[X])
    (_hmonic : f.Monic) (_hdeg : f.degree ≥ 1) (_hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r),
    2 ≤ Metric.ediam (connectedComponentIn (levelSet f) 0)

/-- **Sublevel component of 0 for zⁿ has diameter 2.**
The statement that, for every natural number $n \ge 1$, the connected component containing $0$ of
$\{ z \in \mathbb{C} : |z^n| \le 1 \}$ has diameter exactly $2$ (in $[0, \infty]$).

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, when all roots $z$ of a monic
polynomial $f$ satisfy $|z| \le r$ with $0 \le r \le 1/2$, the component of
$\{ z : |f(z)| \le 1 \}$ containing $0$ has diameter at least $2$, which $f(z) = z^n$ shows is
best possible. -/
def monomialDiameter : Prop :=
  ∀ (n : ℕ) (_hn : 1 ≤ n),
    Metric.ediam (connectedComponentIn (levelSet ((X : ℂ[X]) ^ n)) 0) = 2

/-- The statement that for `1 / 2 < r ≤ (√5 - 1) / 2`, every monic polynomial of positive degree
whose roots `z` all satisfy `‖z‖ ≤ r` has the component containing `0` of its closed unit sublevel
set of diameter greater than `1 / r`. -/
def positiveMidLower : Prop :=
  ∀ (r : ℝ) (_hr₀ : 1 / 2 < r)
    (_hr₁ : r ≤ (Real.sqrt 5 - 1) / 2) (f : ℂ[X]) (_hmonic : f.Monic)
    (_hdeg : f.degree ≥ 1) (_hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r),
    ENNReal.ofReal (1 / r) < Metric.ediam (connectedComponentIn (levelSet f) 0)

/-- The statement that for `(√5 - 1) / 2 ≤ r ≤ 1`, every monic polynomial of positive degree whose
roots `z` all satisfy `‖z‖ ≤ r` has the component containing `0` of its closed unit sublevel set of
diameter greater than `2 - r ^ 2`. -/
def positiveMidUpper : Prop :=
  ∀ (r : ℝ) (_hr₀ : (Real.sqrt 5 - 1) / 2 ≤ r)
    (_hr₁ : r ≤ 1) (f : ℂ[X]) (_hmonic : f.Monic) (_hdeg : f.degree ≥ 1)
    (_hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r),
    ENNReal.ofReal (2 - r ^ 2) < Metric.ediam (connectedComponentIn (levelSet f) 0)

/--
**Negative form of Erdős problem #1048.** This is the statement that for some real `r` with
`0 < r < 2` some monic polynomial `f` of positive degree whose roots `z` all satisfy `‖z‖ ≤ r` has
every connected component of its strict unit sublevel set `{z : ‖f z‖ < 1}` of diameter at most
`2 - r`. Erdős Problems, Problem #1048, records the problem as disproved. Source: Pommerenke [Po61],
per erdosproblems.com/1048, https://www.erdosproblems.com/1048. Moved from
`OpenConjectures/Analysis/ErdosProblem1048`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

/-- **Sublevel sets of zⁿ - rⁿ with r > 1 have n components.**
For every real $r > 1$ and every natural number $n \ge 1$, the closed sublevel set
$\{ z \in \mathbb{C} : |z^n - r^n| \le 1 \}$ has exactly $n$ connected components.

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, for $r > 1$ and $f(z) = z^n - r^n$,
the set $\{ z : |f(z)| \le 1 \}$ has $n$ connected components, all with diameter tending to $0$
as $n \to \infty$. -/
public theorem_wanted componentCount_holds : componentCount

/-- **Diameters of sublevel components of zⁿ - rⁿ tend to zero.**
For every real $r > 1$ and every $\varepsilon > 0$, for all sufficiently large natural numbers $n$,
every connected component of $\{ z \in \mathbb{C} : |z^n - r^n| \le 1 \}$ has diameter less than
$\varepsilon$. Diameters are taken in $[0, \infty]$.

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, for $r > 1$ and $f(z) = z^n - r^n$,
the set $\{ z : |f(z)| \le 1 \}$ has $n$ connected components, all with diameter tending to $0$
as $n \to \infty$. -/
public theorem_wanted smallDiameter_holds : smallDiameter

/-- **Some sublevel component has diameter above 2 - r when r ≤ 1.**
For every real $r$ with $0 < r \le 1$ and every monic polynomial $f \in \mathbb{C}[X]$ of degree at
least $1$ all of whose roots $z$ satisfy $|z| \le r$, some connected component of the strict
sublevel set $\{ z \in \mathbb{C} : |f(z)| < 1 \}$ has diameter strictly greater than $2 - r$.
Diameters are taken in $[0, \infty]$.

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, when $0 < r \le 1$, the set
$\{ z : |f(z)| < 1 \}$ has a connected component of diameter greater than $2 - r$. -/
public theorem_wanted positiveLeOne_holds : positiveLeOne

/--
**The diameter-`2` bound for `0 ≤ r ≤ 1 / 2`.** This is the statement that for `0 ≤ r ≤ 1 / 2`,
every monic polynomial of positive degree whose roots `z` all satisfy `‖z‖ ≤ r` has the component
containing `0` of its closed unit sublevel set of diameter at least `2`. Source: Pommerenke [Po61],
per erdosproblems.com/1048, https://www.erdosproblems.com/1048. Moved from
`OpenConjectures/Analysis/ErdosProblem1048`.
-/
public theorem_wanted positiveLeHalf_holds : positiveLeHalf

/-- **Unit sublevel component of zⁿ at the origin has diameter 2.**
For every natural number $n \ge 1$, the connected component containing $0$ of
$\{ z \in \mathbb{C} : |z^n| \le 1 \}$ has diameter exactly $2$ (in $[0, \infty]$).

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, when all roots $z$ of a monic
polynomial $f$ satisfy $|z| \le r$ with $0 \le r \le 1/2$, the component of
$\{ z : |f(z)| \le 1 \}$ containing $0$ has diameter at least $2$, which $f(z) = z^n$ shows is
best possible. -/
public theorem_wanted monomialDiameter_holds : monomialDiameter

/--
**The `1 / r` bound for `1 / 2 < r ≤ (√5 - 1) / 2`.** This is the statement that for
`1 / 2 < r ≤ (√5 - 1) / 2`, every monic polynomial of positive degree whose roots `z` all satisfy
`‖z‖ ≤ r` has the component containing `0` of its closed unit sublevel set of diameter greater than
`1 / r`. Source: Pommerenke [Po61], per erdosproblems.com/1048, https://www.erdosproblems.com/1048.
Moved from `OpenConjectures/Analysis/ErdosProblem1048`.
-/
public theorem_wanted positiveMidLower_holds : positiveMidLower

/--
**The `2 - r ^ 2` bound for `(√5 - 1) / 2 ≤ r ≤ 1`.** This is the statement that for
`(√5 - 1) / 2 ≤ r ≤ 1`, every monic polynomial of positive degree whose roots `z` all satisfy
`‖z‖ ≤ r` has the component containing `0` of its closed unit sublevel set of diameter greater than
`2 - r ^ 2`. Source: Pommerenke [Po61], per erdosproblems.com/1048,
https://www.erdosproblems.com/1048. Moved from `OpenConjectures/Analysis/ErdosProblem1048`.
-/
public theorem_wanted positiveMidUpper_holds : positiveMidUpper

end MathlibExt.Analysis.ErdosProblem1048Wanted
