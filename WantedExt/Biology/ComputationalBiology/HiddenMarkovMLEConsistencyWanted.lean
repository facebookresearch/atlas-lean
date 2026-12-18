/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Consistency of maximum likelihood for finite hidden Markov models

Baum and Petrie (1966) state that for a stationary hidden Markov model whose hidden chain and
observations take values in finite sets, the maximum likelihood estimator is consistent, with the
parameter identified only up to the equivalence of parameters that induce the same law of the
observations (for example, relabelling the hidden states). Douc, Moulines and Rydén (2004,
Theorem 1) prove strong consistency in a general setting under assumptions (A1)–(A5), where (A5)
is identifiability. In the finite positive model below their regularity assumptions reduce to
positivity, continuity and compactness, but these do not imply (A5): two distinct parameters with
the same weights give the same observation law. Without (A5) the estimator converges only to the
equivalence class of the true parameter (`tendsto_infDist_equivClass`); convergence to the
parameter itself needs (A5) as the separate hypothesis `hid` of `tendsto_mle_of_identifiable`.
Their Theorem 1 is stated for a conditional likelihood; their Section 4 compares it with the
stationary likelihood used here.

The model here: hidden states `Fin r`, symbols `Fin K`, a parameter set `Θ` that is a nonempty
compact subset of `ℝ^p`, and maps `θ ↦ (P_θ, e_θ, π_θ)` continuous on `Θ`, where `P_θ` is a
transition matrix and `e_θ` an emission matrix with all entries positive on `Θ`, and `π_θ` is a
stationary distribution of `P_θ`. Each `θ` gives the hidden Markov model
`Cslib.MachineLearning.Sequence.HiddenMarkov.HMM` with initial weights `π_θ`, transitions `P_θ`
and emissions `e_θ`, and its `likelihood` of the observations `y_0, …, y_n` is

  `p̄_θ(y_0, …, y_n) = ∑_{x_0, …, x_n} π_θ(x_0) e_θ(x_0, y_0)
    ∏_{i=1}^n P_θ(x_{i-1}, x_i) e_θ(x_i, y_i)`.

The observations `Y_0, Y_1, …` form the stationary observation process of `θ*`: their law `Q` on
`ℕ → Fin K` has these cylinder probabilities at `θ = θ*`. The log-likelihood of the first
`n + 1` observations is `𝓛_n(θ) = log p̄_θ(Y_0, …, Y_n)` (the full stationary joint likelihood),
and an estimator is any sequence of measurable maps, the `n`-th a function of `Y_0, …, Y_n` only,
choosing a maximizer of `𝓛_n` over `Θ`. Two parameters are equivalent when they give the same
observation law.

Not recorded here: asymptotic normality (Douc, Moulines and Rydén 2004, Theorem 4), whose
statement for the full parameter set needs a characterization of the equivalence classes beyond
the chart-restricted form; and the models with continuous observations.

Sources: L. E. Baum and T. Petrie, "Statistical inference for probabilistic functions of finite
state Markov chains", Annals of Mathematical Statistics 37 (1966) 1554–1563,
doi:10.1214/aoms/1177699147; R. Douc, É. Moulines and T. Rydén, "Asymptotic properties of the
maximum likelihood estimator in autoregressive models with Markov regime", Annals of Statistics
32 (2004) 2254–2304, doi:10.1214/009053604000000021, Theorem 1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Sequence.HiddenMarkov
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Domains.Biology.ComputationalBiology.HiddenMarkovMLEConsistencyTendstoInfDistEquivClass

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.HiddenMarkovMLEConsistencyWanted

open MeasureTheory Filter Topology
open Cslib.MachineLearning.Sequence.HiddenMarkov (HMM likelihood)

/-- **Strong consistency under identifiability** (Douc, Moulines and Rydén 2004, Theorem 1, in
the finite positive model): for a regular finite hidden Markov family (nonempty compact `Θ`;
continuous `P_θ`, `e_θ`, `π_θ` on `Θ`; positive transition and emission probabilities; `π_θ` a
stationary probability vector), a true parameter `θ* ∈ Θ` that is identifiable in `Θ` (every
`θ ∈ Θ` equivalent to `θ*` equals `θ*`), its stationary observation law `Q` (a probability
measure) and any maximum likelihood estimator `θhat`, almost surely `θhat n → θ*`.

Source: Douc, Moulines and Rydén (2004), Theorem 1. -/
public theorem_wanted tendsto_mle_of_identifiable {p r K : ℕ} (M : HMMFamily p r K)
    (hM : M.Regular) (θstar : EuclideanSpace ℝ (Fin p)) (hθ : θstar ∈ M.Θ)
    (hid : ∀ θ ∈ M.Θ, M.Equiv θ θstar → θ = θstar)
    (Q : Measure (ℕ → Fin K)) [IsProbabilityMeasure Q] (hQ : M.IsObsLaw θstar Q)
    (θhat : ℕ → (ℕ → Fin K) → EuclideanSpace ℝ (Fin p)) (hθhat : M.IsMLE θhat) :
    ∀ᵐ ω ∂Q, Tendsto (fun n => θhat n ω) atTop (𝓝 θstar)

end WantedExt.Biology.ComputationalBiology.HiddenMarkovMLEConsistencyWanted
