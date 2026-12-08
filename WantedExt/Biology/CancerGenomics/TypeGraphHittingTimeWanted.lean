/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.TypeGraphHittingTime

/-!
# Growth of non-target types and the target hitting time on a type graph

Nicholson and Antal study a continuous-time multitype branching process on a finite directed
acyclic type graph, started from `z` root cells
(`Domains.Biology.CancerGenomics.TypeGraphHittingTime.Model.population`). Their Theorem 3 says
that, with probability one, every non-target population grows like `W Φ_x e^{λ t}`, where `W`
has the binomial–Erlang law. Their Theorem 1 says that, as the target seeding rates `ν(x, N)`
tend to `0`, the probability that the target hitting time `T` exceeds `μ + t` tends to
`((λ/α) / (1 + e^{λ t}) + β/α)^z`. Both are stated here.

The path weights, the last-edge recursion `φ_y = ∑_{x → y} Φ_x ν(x, y)`, the path-graph formulas
of equation (9), the identity between equations (4) and (5), the limits of the limit law and the
divergence of the centring `μ` as the seeding rates vanish are proved in
`Domains.Biology.CancerGenomics.TypeGraphHittingTime`.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.TypeGraphHittingTimeWanted

open MeasureTheory ProbabilityTheory Filter Topology Real
open Domains.Biology.CancerGenomics.TypeGraphHittingTime

open scoped NNReal ENNReal

/-- **Almost sure exponential growth of the non-target types.** Let `M` be a model whose type
graph is acyclic, whose root is not the target, whose root fitness is positive, `λ > 0`, in
which every type other than the root and the target is less fit than the root, `λ(x) < λ`, and
whose target has no outgoing edge. Start from `z` root cells. Then there is a random variable
`W` of the driving steps, whose law is the binomial–Erlang mixture with `z` trials, success
probability `λ/α` and rate `λ/α` (the law of a sum of `K` independent exponential variables of
rate `λ/α` with `K` binomial with `z` trials and success probability `λ/α`), such that for
almost every driving sequence `ω` of law `M.inputMeasure` and every type `x` other than the
target,

$$\lim_{t \to \infty} e^{-\lambda t} Z_x(t) = W(\omega)\, \Phi_x,$$

where `Φ_1 = 1` and `Φ_x = φ_x / (λ - λ(x))` for the other types.

Source: M. D. Nicholson, T. Antal, "Competing evolutionary paths in growing populations with
applications to multidrug resistance", *PLoS Computational Biology* 15(4) (2019) e1006866,
Materials and methods, Theorem 3. -/
public theorem_wanted ae_tendsto_population {V : Type*} [Fintype V] [DecidableEq V]
    (M : Model V) (hM : M.Assumptions) (hsink : ∀ y, ¬ M.graph.Adj M.target y) (z : ℕ) :
    ∃ W : (ℕ → ((V → ℕ) → V → ℕ) × ℝ) → ℝ,
      HasLaw W (binomialErlangMeasure z (M.rootFitness / M.birth M.root)
        (M.rootFitness / M.birth M.root)) M.inputMeasure ∧
      ∀ᵐ ω ∂M.inputMeasure, ∀ x, x ≠ M.target →
        Tendsto (fun t : ℝ => Real.exp (-(M.rootFitness * t)) * (M.population z ω t x : ℝ))
          atTop (𝓝 (W ω * M.growthAmplitude x))

/-- **Limit law of the centred target hitting time.** Let `M` be a model whose type graph is
acyclic, whose root is not the target, whose root fitness is positive, `λ > 0`, and in which
every type other than the root and the target is less fit than the root, `λ(x) < λ`. Start from
`z` root cells. Let `s_k → 0` be target seeding rates such that the total target weight `φ_N` of
`M.withSeeding s_k` (the model with `ν(x, N) = s_k(x)` and all other rates unchanged) is
positive for every `k`, and let `μ_k` and `T_k` be its centring and target hitting time. Then for
every real `t`,

$$P\big(T_k > \mu_k + t\big) \to
  \Big(\frac{\lambda/\alpha}{1 + e^{\lambda t}} + \frac{\beta}{\alpha}\Big)^z,$$

with the root's `α`, `β` and `λ = α - β`. The event is written `ENNReal.ofReal (μ_k + t) < T_k`
in `ℝ≥0∞`, which is `T_k > μ_k + t` when `μ_k + t ≥ 0`; this holds for all large `k`, since
`μ_k → ∞` (`Model.tendsto_centring_withSeeding`).

Source: M. D. Nicholson, T. Antal, "Competing evolutionary paths in growing populations with
applications to multidrug resistance", *PLoS Computational Biology* 15(4) (2019) e1006866,
Theorem 1, equation (4). -/
public theorem_wanted tendsto_hittingTime {V : Type*} [Fintype V] [DecidableEq V]
    (M : Model V) (hM : M.Assumptions) (z : ℕ) (s : ℕ → V → ℝ≥0)
    (hs : Tendsto s atTop (𝓝 0))
    (hphi : ∀ k, 0 < (M.withSeeding (s k)).totalWeight M.target) (t : ℝ) :
    Tendsto (fun k => (M.withSeeding (s k)).inputMeasure.real
        {ω | ENNReal.ofReal ((M.withSeeding (s k)).centring + t) <
          (M.withSeeding (s k)).hittingTime z ω})
      atTop (𝓝 (hittingLimit (M.birth M.root) (M.death M.root) z t))

end WantedExt.Biology.CancerGenomics.TypeGraphHittingTimeWanted
