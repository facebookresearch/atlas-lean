/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.TimeSeries.LocalSimilarity

/-!
# Half-normal limit for the maximum of an iid walk

This is a limit for a single walk, not a Gaussian inequality for a fixed sample or for the
signed local similarity score. In a lag window the endpoint at prefixes `(i,j)` uses `min i j`
increments: a long observation series can still have short diagonal prefixes. Even uniform
*absolute* CDF error gives no uniform *relative* estimate of a shrinking tail.

The functional limit theorem for polygonal paths is proved in `MathlibExt.Probability.Donsker`
and the Brownian maximum law in
`MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs`.
Identifying the discrete maximum under scaling and passing to uniform CDF
convergence are separate steps.
-/

public section

open Filter MeasureTheory ProbabilityTheory

namespace ProbabilityTheory.ReflectedWalk

/-- Erdős–Kac maximum theorem. For iid centered real increments with positive finite variance
`σ²`, let `Mₘ` be the largest of the partial sums `S₀, …, Sₘ`, starting with the empty sum.
The distribution function of `Mₘ / (σ √m)` converges uniformly on the nonnegative half-line
to that of the absolute value of a standard normal variable. The cutoff `m` may depend on the
error tolerance, but not on the evaluation point `y`.

Durno, Hanson, Konwar and Hallam, *Expanding the boundaries of local similarity analysis*, BMC
Genomics 14 (Suppl 1) (2013), S3, Theorem 3 and the display after it (p. 4), which state this
uniform limit and credit it to V. B. Nevzorov and V. V. Petrov, *On the distribution of the maximum
cumulative sum of independent random variables*, Theory of Probability and its Applications 14
(1969), 682–687; the limit law goes back to P. Erdős and M. Kac, Bulletin of the American
Mathematical Society 52 (1946), 292–302. -/
theorem_wanted prefixMax_halfNormal_uniform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hIndep : iIndepFun Z μ) (hLaw : ∀ k, IdentDistrib (Z k) (Z 0) μ μ)
    (h₂ : MemLp (Z 0) 2 μ) (hMean : ∫ ω, Z 0 ω ∂μ = 0)
    (hVar : variance (Z 0) μ = σ ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ y : ℝ, 0 ≤ y →
      |μ.real {ω | prefixMax (List.ofFn fun k : Fin m => Z k ω) ≤ σ * Real.sqrt m * y} -
        LocalSimilarity.halfNormalCDF y| < ε

end ProbabilityTheory.ReflectedWalk
