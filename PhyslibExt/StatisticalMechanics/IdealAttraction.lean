/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Ideal attraction for a pressure on the positive half-plane

## i. Overview

The first coordinate is the inverse temperature. We restrict it and the attraction strength
by their types, leaving both the field and the trial shift unrestricted. The transform uses
a real supremum, as in the accompanying formalization of the preprint.

## ii. Key definitions

`shiftedParameter` specifies where `branch` samples the pressure. `transform` takes the
supremum of the branches, while `IsActiveShift` compares their values directly.

## iii. Table of contents

* A. Field shifts and the variational pressure

## iv. References

* [OpenAI, *A radial continuum phase transition with algebraic decay*
  (§4, Definition 4.1, p. 13)][openai2026radial], unrefereed preprint.
* [OpenAI, *openai/math*, revision 3344da59
  (lean/OAI/Probability/RadialTransition/IdealAttraction.lean,
  lines 18–25)][openai2026math3344da59].
-/

@[expose] public noncomputable section

namespace StatisticalMechanics.IdealAttraction

/-! ## A. Field shifts and the variational pressure -/

variable (Q : Set.Ioi (0 : ℝ) × ℝ → ℝ) (a : Set.Ioi (0 : ℝ)) (x : Set.Ioi (0 : ℝ) × ℝ)

/-- For positive attraction strength `a`, a point `x = (β, h)` with `β > 0` and a real
shift `u`, keep the inverse temperature and replace the field by `h + β a u`.

Source: [OpenAI, *A radial continuum phase transition with algebraic decay*
(§4, Definition 4.1, after (4.1), p. 13)][openai2026radial]; see also
[OpenAI, *openai/math*, revision 3344da59
(lean/OAI/Probability/RadialTransition/IdealAttraction.lean,
lines 18–19)][openai2026math3344da59]. -/
def shiftedParameter (u : ℝ) : Set.Ioi (0 : ℝ) × ℝ :=
  (x.1, x.2 + x.1.val * a.val * u)

/-- At `x = (β, h)` with `β > 0` and strength `a > 0`, the branch for a real shift `u`
evaluates pressure `Q` at `(β, h + β a u)` and subtracts the cost `β a u² / 2`.

Source: [OpenAI, *openai/math*, revision 3344da59
(lean/OAI/Probability/RadialTransition/IdealAttraction.lean,
lines 18–19)][openai2026math3344da59] and
[OpenAI, *A radial continuum phase transition with algebraic decay*
(§4, Definition 4.1, (4.1), p. 13)][openai2026radial]. -/
def branch (u : ℝ) : ℝ :=
  Q (shiftedParameter a x u) - x.1.val * a.val * u ^ 2 / 2

/-- The ideal-attraction transform of `Q` with positive strength `a` at a point `x` of
positive inverse temperature is the real supremum of its branch values over all real shifts.
For branches unbounded above this returns zero by the real supremum convention in Lean.

Source: [OpenAI, *openai/math*, revision 3344da59
(lean/OAI/Probability/RadialTransition/IdealAttraction.lean,
lines 21–22)][openai2026math3344da59] and
[OpenAI, *A radial continuum phase transition with algebraic decay*
(§4, Definition 4.1, (4.1), p. 13)][openai2026radial]. -/
def transform : ℝ := ⨆ u : ℝ, branch Q a x u

/-- For positive strength `a` and positive inverse temperature at `x`, a real shift `u` is
active for pressure `Q` if its branch value is at least that of every real competitor.

Source: [OpenAI, *openai/math*, revision 3344da59
(lean/OAI/Probability/RadialTransition/IdealAttraction.lean,
lines 24–25)][openai2026math3344da59] and
[OpenAI, *A radial continuum phase transition with algebraic decay*
(§4, Definition 4.1, after (4.1), p. 13)][openai2026radial]. -/
def IsActiveShift (u : ℝ) : Prop := IsMaxOn (branch Q a x) Set.univ u

end StatisticalMechanics.IdealAttraction
