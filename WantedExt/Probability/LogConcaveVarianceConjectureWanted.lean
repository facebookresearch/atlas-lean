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

/--
The statement that there is a real `C` such that for every `n` and every log-concave density `f` on
`ℝⁿ` (measurable, nonnegative, with `f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)` for
`0 < t < 1`) that is integrable with `∫ f = 1` and `∫ xᵢ f = 0` for every `i`,
`∫ ‖x‖⁴ f - (∫ ‖x‖² f)² ≤ C * λ_f * ∫ ‖x‖² f`, where `λ_f = ⨆ θ, ∫ ⟨x, θ⟩² f`, the supremum over
unit vectors `θ`.

Alonso-Gutiérrez and Bastero (2018) state it as their Conjecture 1.3, the "general variance
conjecture" for centred log-concave random vectors, write that "it is not clear whether these
conjectures are equivalent since the general case is not deduced from the isotropic case", and write
that "Not many examples are known to verify these conjectures".

They obtain it from the Kannan–Lovász–Simonovits spectral gap conjecture (their Conjecture 1.2) as
"the particular case in which g(X) = |X|² but X is not necessarily isotropic".

Three unrefereed preprints claim proofs of the KLS conjecture: Z. Song and X. Zhang, An O(1) Bound
for the KLS Constant, arXiv:2610.01447v2 (4 October 2026); P. Bizeul, B. Klartag and J. Lehec,
Presenting a proof of the Kannan-Lovasz-Simonovits conjecture, arXiv:2610.05474 (4 October 2026); K.
Balasubramanian and S. Kasiviswanathan, A Dimension-Free Bound on the Poincaré Constant of Isotropic
Log-Concave Measures, arXiv:2610.07728 (v1 6 October 2026).

Source: Convex Geometry and its Applications, Oberwolfach Rep. 9 (2012), no. 4, 3473–3548,
doi:10.4171/owr/2012/59; D. Alonso-Gutiérrez and J. Bastero, The variance conjecture on hyperplane
projections of the ℓ_p^n balls, Rev. Mat. Iberoam. 34 (2018), no. 2, 879–904, doi:10.4171/rmi/1007,
§1.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Probability.LogConcaveVarianceConjectureWanted
