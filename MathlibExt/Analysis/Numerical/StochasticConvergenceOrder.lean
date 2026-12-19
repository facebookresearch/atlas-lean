/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Strong and weak orders at a fixed terminal time

The strong order compares jointly defined real-valued terminal values in mean absolute error.
The weak order compares expected test-function values under their laws and needs no coupling.
For a fixed terminal time $T>0$, rates in the number $N$ of time steps are equivalent to rates
in the step size $T/N$ by absorbing a fixed power of $T$ into the error constant. These
predicates describe terminal errors; they do not assert a convergence rate for a particular
scheme or impose a model for generating the terminal values.
-/

@[expose] public section

open MeasureTheory

namespace MathlibExt.Analysis.Numerical

/-- **Strong order of convergence at terminal time.** Let `X` be the exact terminal value
and `Y N` the terminal approximation on an `N`-step grid. Both are given on the same
probability space with measure `μ`. The predicate uses that supplied coupling; it does not
construct a numerical scheme or require proof that the two values use the same Brownian
driver. The order `γ` is positive, and `X` and all positive-grid approximations are almost
everywhere measurable. There are a nonnegative constant `C` and a positive threshold `N₀`
such that for every `N ≥ N₀` the absolute error is integrable and
$\mathbb{E}|Y_N-X| \le C N^{-\gamma}$.

Source for the terminal mean-absolute-error rate: D. J. Higham, *An algorithmic introduction
to numerical simulation of stochastic differential equations*, SIAM Review 43 (2001),
525–546, §5, equations (5.1)–(5.2).
https://www.maths.ed.ac.uk/~dhigham/Publications/P42.pdf -/
def HasStrongConvergenceOrder {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (Y : ℕ → Ω → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ AEMeasurable X μ ∧ (∀ N : ℕ, 0 < N → AEMeasurable (Y N) μ) ∧
    ∃ (C : ℝ), 0 ≤ C ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀,
      Integrable (fun ω ↦ |Y N ω - X ω|) μ ∧
        (∫ ω, |Y N ω - X ω| ∂μ) ≤ C * (N : ℝ) ^ (-γ)

/-- **Weak order of convergence at terminal time.** Let `μ` be the law of the exact real-valued
terminal value and `ν N` the law of the terminal approximation on an `N`-step grid. For a
positive order `β`, each `g` in the class of real-valued test functions `G` must be integrable
under `μ`. For each such `g` there are a nonnegative constant `C` and a positive threshold `N₀`
such that for every `N ≥ N₀`, `g` is integrable under `ν N` and the absolute difference of its
expectations is at most $C N^{-\beta}$. The constant and threshold may depend on `g`; no joint
coupling of the exact and approximate values is required. The predicate abstracts the
terminal expectation-rate formula: it neither constructs an ODE or SDE scheme nor imposes
the smoothness and polynomial-growth conditions on test functions discussed by Higham.

Sources for the expectation-rate formula: D. J. Higham, *An algorithmic introduction to numerical
simulation of stochastic differential equations*, SIAM Review 43 (2001), 525–546, §5,
equations (5.5)–(5.6),
https://www.maths.ed.ac.uk/~dhigham/Publications/P42.pdf. For the fixed-test-function convention,
see S. Larsson, *Numerical Methods for Stochastic ODEs* (2009), §2 and Theorem 7,
https://www.math.chalmers.se/~stig/underv/halmstad/NumericalLectureNotes.pdf. -/
def HasWeakConvergenceOrder (μ : ProbabilityMeasure ℝ) (ν : ℕ → ProbabilityMeasure ℝ)
    (G : Set (ℝ → ℝ)) (β : ℝ) : Prop :=
  0 < β ∧ ∀ g ∈ G, Integrable g (μ : Measure ℝ) ∧
    ∃ (C : ℝ), 0 ≤ C ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀,
      Integrable g (ν N : Measure ℝ) ∧
        |(∫ x, g x ∂(ν N : Measure ℝ)) - (∫ x, g x ∂(μ : Measure ℝ))| ≤ C * (N : ℝ) ^ (-β)

end MathlibExt.Analysis.Numerical
