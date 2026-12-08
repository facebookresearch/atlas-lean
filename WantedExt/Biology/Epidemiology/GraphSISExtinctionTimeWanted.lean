/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fast and slow die-out of the SIS epidemic on a finite graph

On a finite connected graph `G` with `n` vertices and adjacency matrix `A`, the SIS (contact)
process is the continuous-time Markov chain on the sets `X ⊆ V` of infected vertices in which a
healthy vertex becomes infected at rate `β` times its number of infected neighbours and an
infected vertex recovers at rate `δ = 1`; the extinction time `τ` is the hitting time of `∅`.
Ganesh, Massoulié and Towsley (2005) showed:

* (Theorem 3.1) if `β ρ(A) < 1`, then `P(X(t) ≠ ∅) ≤ √(n |X(0)|) exp ((β ρ(A) - 1) t)` and
  `E τ ≤ (log n + 1) / (1 - β ρ(A))`;
* (Theorem 4.1) if `β η(m) > 1`, where `η(m)` is the least ratio `E(S, Sᶜ) / |S|` over the
  nonempty vertex sets `S` with `|S| ≤ m` (`m ≤ n / 2`), then with `r = 1 / (β η(m))` the
  extinction time exceeds `⌊r^(-(m-1))⌋ / (2m)` with probability at least
  `((1 - r) / e) (1 + O(r^m))`.

The `O(r^m)` term of Theorem 4.1 is not quantified in the source. The theorem
`prob_extinctionTime_gt_ge` is proved in
`Domains.Biology.Epidemiology.GraphSISExtinctionTimeProbExtinctionTimeGtGe`, and `jumpRate`,
`sisRateMatrix`, `cutSize`, `isoperimetric` and `dieOutConstant` are defined there. The chain is
the continuous-time Markov chain of
`MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path`.

Sources: A. Ganesh, L. Massoulié and D. Towsley, "The effect of network topology on the spread
of epidemics", Proc. IEEE INFOCOM 2005, vol. 2, 1455–1466, Section 2, Theorem 3.1
(Eqs. (2)–(3)), Eq. (4) and Theorem 4.1 (Eqs. (6)–(7)).
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Domains.Biology.Epidemiology.GraphSISExtinctionTimeProbExtinctionTimeGtGe

@[expose] public section

namespace WantedExt.Biology.Epidemiology.GraphSISExtinctionTimeWanted

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The spectral radius `ρ(A)` of the adjacency matrix of `G`, as a real number. -/
noncomputable def adjSpectralRadius (G : SimpleGraph V) : ℝ :=
  (spectralRadius ℂ ((G.adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal

/-- **Fast die-out, survival probability** (Ganesh, Massoulié and Towsley 2005, Theorem 3.1,
Eq. (2)). Let `G` be a finite connected graph on `n` vertices with adjacency spectral radius
`ρ(A)`, let `β > 0` with `β ρ(A) < 1`, and run the SIS process with infection rate `β` and
recovery rate `1` from the set `X₀` (`hQ` records that its rate matrix is a rate matrix). Then
for every `t ≥ 0`, `P(X(t) ≠ ∅) ≤ √(n |X₀|) exp ((β ρ(A) - 1) t)`.

Source: A. Ganesh, L. Massoulié and D. Towsley, "The effect of network topology on the spread of
epidemics", in *Proceedings of IEEE INFOCOM 2005*, vol. 2, pp. 1455–1466, Theorem 3.1,
doi:10.1109/INFCOM.2005.1498374. -/
theorem_wanted prob_ne_empty_le (G : SimpleGraph V) (hG : G.Connected) (β : ℝ) (hβ : 0 < β)
    (hρ : β * adjSpectralRadius G < 1) (hQ : IsRateMatrix (sisRateMatrix G β 1))
    (X₀ : Finset V) (t : ℝ≥0) :
    (ctmcInputMeasure hQ).real {ω | ctmcPath (sisRateMatrix G β 1) X₀ ω t ≠ ∅} ≤
      Real.sqrt (Fintype.card V * X₀.card) * Real.exp ((β * adjSpectralRadius G - 1) * t)

/-- **Fast die-out, expected extinction time** (Ganesh, Massoulié and Towsley 2005,
Theorem 3.1, Eq. (3)). Let `G` be a finite connected graph on `n` vertices with adjacency
spectral radius `ρ(A)`, let `β > 0` with `β ρ(A) < 1`, and run the SIS process with infection
rate `β` and recovery rate `1` from any set `X₀` (`hQ` records that its rate matrix is a rate
matrix). Then the expected extinction time satisfies `E τ ≤ (log n + 1) / (1 - β ρ(A))`.

Source: A. Ganesh, L. Massoulié and D. Towsley, "The effect of network topology on the spread of
epidemics", in *Proceedings of IEEE INFOCOM 2005*, vol. 2, pp. 1455–1466, Theorem 3.1,
doi:10.1109/INFCOM.2005.1498374. -/
theorem_wanted lintegral_extinctionTime_le (G : SimpleGraph V) (hG : G.Connected) (β : ℝ)
    (hβ : 0 < β) (hρ : β * adjSpectralRadius G < 1) (hQ : IsRateMatrix (sisRateMatrix G β 1))
    (X₀ : Finset V) :
    ∫⁻ ω, ctmcHittingTime (sisRateMatrix G β 1) X₀ {∅} ω ∂(ctmcInputMeasure hQ) ≤
      ENNReal.ofReal ((Real.log (Fintype.card V) + 1) / (1 - β * adjSpectralRadius G))

end WantedExt.Biology.Epidemiology.GraphSISExtinctionTimeWanted
