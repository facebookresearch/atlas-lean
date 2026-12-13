/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StationaryPath
public import Domains.Biology.Biophysics.CurrentFluctuationTheorem
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # Feynman–Kac formula for chord currents -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted
open scoped NNReal

namespace WantedExt.StatisticalMechanics

/-- The signed current along chord `l` through time `t`, as a limit over uniform partitions.
For each `n`, split `[0, t]` into the `n + 1` intervals with endpoints `t k / (n + 1)` and
`t (k + 1) / (n + 1)`, `k = 0, …, n`, and add `M.increment l a b` over them, where `a` and `b`
are the path's states at the left and right endpoints: `1` when `(a, b) = M.chord l`, `-1`
when `(b, a) = M.chord l`, and `0` otherwise. Both `0` and `t` are sampled. The current is the
limit of these sums as `n → ∞`; when they have no limit, it is the unspecified value that
`limUnder` gives. -/
noncomputable def chordCurrent {Ω ι : Type*} [DecidableEq Ω]
    (M : SchnakenbergNetwork Ω ι) (l : ι) (t : ℝ≥0) (x : ℝ≥0 → Ω) : ℝ :=
  limUnder atTop fun n : ℕ =>
    ∑ k ∈ Finset.range (n + 1),
      M.increment l (x (t * (k : ℝ≥0) / (n + 1 : ℝ≥0)))
        (x (t * (k + 1 : ℝ≥0) / (n + 1 : ℝ≥0)))

/-- **Feynman–Kac formula for chord currents.** For a valid Schnakenberg network on a finite
nonempty state space, let `Q` be the row-oriented rate matrix with off-diagonal rates `M.W`.
For every initial probability vector `ν`, real chord parameter vector `lam`, and `t ≥ 0`,
the exponential of minus the paired chord current is integrable under `ctmcPathMeasure hQ ν`,
and its expectation is `∑ ω₀, ∑ ω', ν ω₀ * (exp (t L_lam)) ω' ω₀`. The diagonal of `L_lam`
is the original negative exit rate, as in `SchnakenbergNetwork.tilted`.

The discrete measurable space and the explicit nonnegativity and normalization of `ν`
express the finite-state probability law; stationarity of `ν` is not required.

Sources: D. Andrieux and P. Gaspard, *Fluctuation theorem for currents and Schnakenberg
network theory*, J. Stat. Phys. 127 (2007), 107–131, Section III, equations (40)–(46),
https://arxiv.org/abs/cond-mat/0512254; A. Faggionato and D. Di Pietro,
*Gallavotti–Cohen-type symmetry related to cycle decompositions for Markov chains and
biochemical applications*, J. Stat. Phys. 143 (2011), 11–32, Section 5.1,
equations (5.1)–(5.2), https://doi.org/10.1007/s10955-011-0161-7. -/
public theorem_wanted feynmanKac_chordCurrents
    {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype ι]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (M : SchnakenbergNetwork Ω ι) (hM : M.Valid)
    (Q : Matrix Ω Ω ℝ) (hQ : IsRateMatrix Q)
    (hW : ∀ ω ω', ω ≠ ω' → Q ω ω' = M.W ω ω')
    (ν : Ω → ℝ) (hν : ∀ ω, 0 ≤ ν ω) (hνsum : ∑ ω, ν ω = 1)
    (lam : ι → ℝ) (t : ℝ≥0) :
    Integrable (fun x => Real.exp (-∑ l, lam l * chordCurrent M l t x))
      (ctmcPathMeasure hQ ν) ∧
    (∫ x, Real.exp (-∑ l, lam l * chordCurrent M l t x) ∂ctmcPathMeasure hQ ν) =
      ∑ ω₀, ∑ ω', ν ω₀ * NormedSpace.exp ((t : ℝ) • M.tilted lam) ω' ω₀

end WantedExt.StatisticalMechanics
