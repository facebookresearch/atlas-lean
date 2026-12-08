/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance

/-!
# Persistence probability of the random replicator polynomial

In a `d`-player two-strategy evolutionary game with random payoffs, the internal
equilibria of the replicator dynamics correspond to the positive roots of
`fₙ(y) = ∑ᵢ C(n, i) aᵢ yⁱ` with `n = d - 1` and i.i.d. standard normal payoff
differences `aᵢ`. The persistence probability `P(fₙ > 0 on (0, ∞))` decays
subexponentially, with rate given by the persistence exponent of a stationary
Gaussian limit process. Twice this is the probability the game has no internal
equilibrium.
-/

@[expose] public section

namespace WantedExt.Biology.ReplicatorPolynomialPersistenceWanted

open MeasureTheory ProbabilityTheory Filter Topology

/-- The replicator polynomial `fₙ(y) = ∑_{i=0}^n (n choose i) aᵢ yⁱ` for a
coefficient vector `a : Fin (n + 1) → ℝ`, where `aᵢ` is the payoff difference
between the two strategies when `i` of the `n` co-players use the first one. -/
noncomputable def replicatorPoly (n : ℕ) (a : Fin (n + 1) → ℝ) (y : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), (n.choose (i : ℕ) : ℝ) * a i * y ^ (i : ℕ)

/-- Persistence probability of the degree-`n` random replicator polynomial:
the probability that `fₙ(y) > 0` for all `y > 0` when the coefficients are
i.i.d. standard normal (the product measure $N(0,1)^{\otimes(n+1)}$ of $n+1$ independent standard
normals). -/
noncomputable def polyPersistence (n : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1).real
    {a | ∀ y : ℝ, 0 < y → 0 < replicatorPoly n a y}

/-- Probability that the degree-`n` random replicator polynomial has no positive
root, i.e. the `d = n + 1`-player game has no internal equilibrium: the
probability that `fₙ(y) ≠ 0` for all `y > 0` when the coefficients are i.i.d.
standard normal. -/
noncomputable def noInternalEquilibriumProb (n : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1).real
    {a | ∀ y : ℝ, 0 < y → replicatorPoly n a y ≠ 0}

/-- Persistence probability of a real-valued process `Z` on `[0, T]`: the
probability that `Z t > 0` for all `t ∈ [0, T]`. For paths that are continuous
on the compact interval this is the event `inf_{0≤t≤T} Z(t) > 0`. -/
noncomputable def processPersistence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : ℝ → Ω → ℝ) (T : ℝ) : ℝ :=
  P.real {ω | ∀ t ∈ Set.Icc 0 T, 0 < Z t ω}

/-- **Persistence probability of the random replicator polynomial**
(Can–Duong–Pham 2019, Theorem 1.1). Let `fₙ(y) = ∑_{i=0}^n C(n,i) aᵢ yⁱ` with
`n = d - 1` and i.i.d. standard normal coefficients `aᵢ`. With `b` the
persistence exponent of the centered stationary Gaussian process `Z` with
correlation `E[Z₀Zₜ] = e^{-t²/4}`, i.e.
`b = -lim_{T→∞} T⁻¹ log P(inf_{0≤t≤T} Z(t) > 0)`, one has
`lim_{n→∞} (log P(fₙ > 0 on (0,∞))) / (π√n) = -b`. The probability that a
random `d`-player two-strategy game has no internal equilibrium is twice the
persistence probability, by symmetry of the coefficients, hence decays like
`exp(-(b+o(1))π√d)`: subexponentially in the number of players.

The conclusion is the conjunction of the polynomial persistence limit, the
identification of the no-internal-equilibrium probability `qₙ` as
`qₙ = 2 * polyPersistence n`, and the corollary limit
`(log qₙ) / (π√(n+1)) → -b` with player count `d = n + 1`. Only the first conjunct is the source's
Theorem 1.1; the source states neither the factor `2` nor the limit in `d`.

The hypotheses state that `Z` is that process: `hGauss` (Gaussian),
`hmean` (centered), `hcov` (stationary covariance `e^{-(s-t)²/4}`). `hcont`
(sample paths a.s. continuous) is the standard regularity condition under which
the persistence event `∀ t ∈ [0,T], Z t > 0` agrees with `inf > 0`. `hb` states
that `b` is the persistence exponent of `Z`.

Sources: Van Hao Can, Manh Hong Duong, Viet Hung Pham, "Persistence probability
of a random polynomial arising from evolutionary game theory", Journal of Applied
Probability 56 (2019), 870–890, Theorem 1.1 (with Lemmas 2.1, 2.3–2.4 and
Propositions 3.1–3.2), https://doi.org/10.1017/jpr.2019.50; arXiv:1804.05908,
https://doi.org/10.48550/arXiv.1804.05908. -/
public theorem_wanted replicator_polynomial_persistence_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℝ → Ω → ℝ)
    (hGauss : IsGaussianProcess Z P)
    (hmean : ∀ t, ∫ ω, Z t ω ∂P = 0)
    (hcov : ∀ s t, covariance (Z s) (Z t) P = Real.exp (-((s - t) ^ 2 / 4)))
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => Z t ω)
    (b : ℝ)
    (hb : Tendsto (fun T : ℝ => Real.log (processPersistence P Z T) / T)
      atTop (𝓝 (-b))) :
    Tendsto (fun n : ℕ => Real.log (polyPersistence n) / (Real.pi * Real.sqrt n))
      atTop (𝓝 (-b)) ∧
    (∀ n, noInternalEquilibriumProb n = 2 * polyPersistence n) ∧
    Tendsto (fun n : ℕ => Real.log (noInternalEquilibriumProb n) /
      (Real.pi * Real.sqrt (n + 1))) atTop (𝓝 (-b))

end WantedExt.Biology.ReplicatorPolynomialPersistenceWanted
