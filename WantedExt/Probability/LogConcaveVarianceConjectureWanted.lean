/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-12182-002`), CC BY 4.0.
# The variance conjecture for log-concave random vectors

Convex Geometry and its Applications (2013), Oberwolfach Reports, DOI 10.4171/owr/2012/59, pp.
3473--3548.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Convex.Function
public import MathlibExt.Probability.Geometry.ThinShell
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Probability.LogConcaveVarianceConjectureWanted

open MeasureTheory

/-- `ℝⁿ`. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The largest eigenvalue `λ_X` of the covariance of the density `f`: the maximum over unit `θ` of
`∫ ⟨x, θ⟩² f` (for a centred density). -/
noncomputable def maxCovEigen {n : ℕ} (f : Rn n → ℝ) : ℝ :=
  ⨆ θ : {θ : Rn n // ‖θ‖ = 1}, ∫ x, inner ℝ x θ.1 ^ 2 * f x

/-- The variance conjecture (Bobkov–Koldobsky; thin shell in non-isotropic form): there is an
absolute constant `C` such that every centred log-concave random vector `X` in `ℝⁿ` (with density
`f`, a log-concave density in the sense of `MathlibExt.Probability.ThinShell.IsLogConcaveDensity`,
integrating to `1`) satisfies `Var |X|² ≤ C λ_X E|X|²`. -/
def conjecture : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : Rn n → ℝ), MathlibExt.Probability.ThinShell.IsLogConcaveDensity f →
    Integrable f → ∫ x, f x = 1 → (∀ i, ∫ x, x i * f x = 0) →
    (∫ x, ‖x‖ ^ 4 * f x) - (∫ x, ‖x‖ ^ 2 * f x) ^ 2 ≤ C * maxCovEigen f * ∫ x, ‖x‖ ^ 2 * f x

-- Carried source audit `OWR-12182-002` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Variance (thin-shell) conjecture follows from KLS via the Poincare inequality
applied to |x|^2. Derived consequence; standard implication. This records external mathematics;
no external Lean proof was replayed or imported by this migration. Source: Pierre Bizeul, Boaz
Klartag and Joseph Lehec, Presenting a proof of the Kannan-Lovasz-Simonovits conjecture (2026),
https://arxiv.org/abs/2610.05474. Moved from
`OpenConjectures/Probability/LogConcaveVarianceConjecture`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Probability.LogConcaveVarianceConjectureWanted
