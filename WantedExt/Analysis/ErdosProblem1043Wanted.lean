/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1043.lean` (google-deepmind/formal-conjectures, commit
f87fce5f938c694fd9bae38ce737f8d16415a1f5):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1043
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Batteries.Util.ProofWanted

@[expose] public section

open MeasureTheory Polynomial
open scoped ENNReal

namespace MathlibExt.Analysis.ErdosProblem1043Wanted

/-! Source record `FC-ErdosProblem1043`, ported from FormalConjectures
`ErdosProblems/1043.lean` (`theorem erdos_1043` and its weak variant)
and checked against erdosproblems.com/1043. Erdős Problems, Problem #1043,
records that "Pommerenke [Po61] (using his previous work [Po59]) proved that
the answer is no" and that "Pommerenke also proved there always exists a line
such that the projection has measure at most $3.3$". The historical positive
length-2 claim is preserved as `conjecture`; its negation is the unregistered
companion `disprovedConjecture`. The 3.3 bound is the companion target
`weakVariant`. -/

/-- The sublevel set `{z : |f(z)| ≤ 1}`. -/
def levelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ ≤ 1}

/-- One-dimensional Hausdorff length of the orthogonal projection of the
sublevel set onto the real line spanned by `u`. -/
noncomputable def projectionLength (f : Polynomial ℂ) (u : ℂ) : ℝ≥0∞ :=
  MeasureTheory.Measure.hausdorffMeasure 1
    ((ℝ ∙ u).orthogonalProjectionOnto '' levelSet f)

/-- The historical uniform length-2 projection claim. -/
def conjecture : Prop :=
  ∀ (f : ℂ[X]), f.Monic → f.degree ≥ 1 →
    ∃ (u : ℂ), ‖u‖ = 1 ∧
    projectionLength f u ≤ 2

/-- Its disproof (companion). -/
def disprovedConjecture : Prop := ¬ conjecture

/-- **Projection bound 3.3 for polynomial sublevel sets.**
The statement that, for every monic polynomial $f \in \mathbb{C}[X]$ of degree at least $1$ there
exists a unit complex number $u$, $|u| = 1$, such that the orthogonal projection of
$\{ z \in \mathbb{C} : |f(z)| \le 1 \}$ onto the real line $\mathbb{R}u$ has one-dimensional
Hausdorff measure at most $3.3$.

Source: Per Erdős Problems #1043 (erdosproblems.com/1043, https://www.erdosproblems.com/1043,
read 28 November 2026), Ch. Pommerenke [Po61] proved that for every monic non-constant $f$ there
is a line onto which the projection of $\{ z : |f(z)| \le 1 \}$ has measure at most $3.3$. -/
def weakVariant : Prop :=
  ∀ (f : ℂ[X]), f.Monic → f.degree ≥ 1 →
    ∃ (u : ℂ), ‖u‖ = 1 ∧
    projectionLength f u ≤ 3.3

/--
**Negative form of Erdős problem #1043.** This is the statement that some monic polynomial `f` of
degree at least `1` is such that, for every unit complex number `u`, the orthogonal projection of
`{z : ‖f z‖ ≤ 1}` onto the real line spanned by `u` has one-dimensional Hausdorff measure greater
than `2`. Erdős Problems, Problem #1043, records the problem as disproved. Source: Pommerenke
[Po61], per erdosproblems.com/1043, https://www.erdosproblems.com/1043. Moved from
`OpenConjectures/Analysis/ErdosProblem1043`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

/-- **Some projection of a polynomial sublevel set has length at most 3.3.**
For every monic polynomial $f \in \mathbb{C}[X]$ of degree at least $1$ there exists a unit complex
number $u$, $|u| = 1$, such that the orthogonal projection of
$\{ z \in \mathbb{C} : |f(z)| \le 1 \}$ onto the real line $\mathbb{R}u$ has one-dimensional
Hausdorff measure at most $3.3$.

Source: Per Erdős Problems #1043 (erdosproblems.com/1043, https://www.erdosproblems.com/1043,
read 28 November 2026), Ch. Pommerenke [Po61] proved that for every monic non-constant $f$ there
is a line onto which the projection of $\{ z : |f(z)| \le 1 \}$ has measure at most $3.3$. -/
public theorem_wanted weakVariant_holds : weakVariant

end MathlibExt.Analysis.ErdosProblem1043Wanted
