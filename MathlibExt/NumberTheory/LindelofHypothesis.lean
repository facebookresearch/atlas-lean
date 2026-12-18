/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lindelöf hypothesis
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

/-!
# The Lindelöf hypothesis and the growth exponent of ζ on the critical line

The Lindelöf hypothesis, the constant `C₆₂ₐ` of Optimization Problem 62a (the infimal
pointwise-growth exponent of `ζ(1/2 + it)`), and the rows of that record. This module also proves
the lower bound `0 ≤ C₆₂ₐ` (`zeroLowerBound_holds`), which holds because `C₆₂ₐ` is an extended
nonnegative real. The other rows, and the Lindelöf hypothesis itself, are requests in
`WantedExt.NumberTheory.LindelofHypothesisWanted`.
-/

open Filter Asymptotics

namespace MathlibExt.NumberTheory.LindelofHypothesisWanted

noncomputable section

/-!
This module also formalizes Optimization Problem 62a from
`teorth/optimizationproblems` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`.
-/

/-- The point `1/2 + it` on the critical line. -/
def criticalLinePoint (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) + Complex.I * (t : ℂ)

/-- The Lindelöf hypothesis: on the critical line, `ζ(1/2 + it)` grows more
slowly than any positive power of `t` as `t → +∞`. -/
def conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun t : ℝ ↦ ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖) =o[atTop]
      (fun t : ℝ ↦ Real.rpow t ε)

/-- A nonnegative exponent `θ` is admitted when every positive `ε` has one
positive constant, chosen before `t`, giving the global pointwise bound. -/
def IsAdmissibleExponent (θ : ℝ) : Prop :=
  0 ≤ θ ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ,
          ‖riemannZeta (criticalLinePoint t)‖ ≤
            C * Real.rpow (1 + |t|) (θ + ε)

/-- The infimal nonnegative pointwise-growth exponent `μ_ζ`. -/
noncomputable def lindelofPointwiseGrowthExponent : ENNReal :=
  sInf {x : ENNReal |
    ∃ θ : ℝ, IsAdmissibleExponent θ ∧ x = ENNReal.ofReal θ}

/-- The constant `C₆₂ₐ = μ_ζ` of the catalogue Optimization Constants in Mathematics. -/
noncomputable abbrev C62a : ENNReal :=
  lindelofPointwiseGrowthExponent

/-- The source's equivalence between the Lindelöf hypothesis and `C₆₂ₐ = 0`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def conjecture_iff_C62a_eq_zero : Prop :=
  conjecture ↔ C62a = 0

/-- The unconditional convexity upper bound `C₆₂ₐ ≤ 1/4`. -/
def convexityUpperBound : Prop :=
  C62a ≤ ENNReal.ofReal (1 / 4 : ℝ)

/-- The Hardy–Littlewood upper bound `C₆₂ₐ ≤ 1/6`. -/
def hardyLittlewoodUpperBound : Prop :=
  C62a ≤ ENNReal.ofReal (1 / 6 : ℝ)

/-- Bourgain's upper bound `C₆₂ₐ ≤ 13/84`. -/
def bourgainUpperBound : Prop :=
  C62a ≤ ENNReal.ofReal (13 / 84 : ℝ)

/-- The trivial lower bound `0 ≤ C₆₂ₐ`. -/
def zeroLowerBound : Prop :=
  0 ≤ C62a

end

/--
The statement that `0 ≤ C62a` (`zeroLowerBound`).

The catalogue Optimization Constants in Mathematics lists the lower bound `0` for its constant C₆₂ₐ
as "Trivial from the definition".

Source: Optimization Constants in Mathematics (crowdsourced repository teorth/optimizationproblems),
constant C₆₂ₐ, `constants/62a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`,
https://github.com/teorth/optimizationproblems, known lower bounds.
-/
theorem zeroLowerBound_holds : zeroLowerBound :=
  zero_le

end MathlibExt.NumberTheory.LindelofHypothesisWanted
