/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.HeterogeneousMeanFieldSIS
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Steady-state error of the heterogeneous mean-field SIS approximation

L. Ying studies the stationary law of the `M`-agent heterogeneous SIS chain of
`Domains.Biology.Epidemiology.HeterogeneousMeanFieldSIS`, whose susceptibilities `θ_m` are
independent and uniform on `[0, 1]`, and compares its infected fraction with the equilibrium
occupancies of the quenched and annealed mean-field models. The statements below are:

* `exists_unique_isQuenchedEquilibrium`, `exists_unique_isAnnealedEquilibrium`: the quenched and
  annealed models have a unique equilibrium occupancy, given by the fixed-point equations (that
  the equilibria of the quenched system are given by it is
  `HeterogeneousMeanFieldSIS.forall_quenchedField_eq_zero_iff`, proved in the `Domains` module);
* `quenched_error`: `E[|X(∞) - x*_{ν_M}|² | ν_M] = O(1/M)`, uniformly in the realised
  susceptibilities `ν_M`;
* `annealed_error`: `E[|X(∞) - x*|²] = O(1/M)`.

Here `X(∞)` is the infected fraction under a stationary distribution of the `M`-agent chain; the
chain with `α > 0` is irreducible, so its stationary distribution is unique, and the statements
hold for every stationary distribution.

The source's Theorem 1 proves these bounds for a general heterogeneous chain under its conditions
A1–A6 (bounded transition rates and jumps, smoothness, stability and robustness of the occupancy
dynamics, and a Lipschitz equilibrium map for the annealed bound); that general theorem is not
stated here, only its application to the heterogeneous SIS model.

## References

* L. Ying, *Poster: Steady-state approximation error of heterogeneous mean-field models*,
  Proceedings of the Twenty-seventh International Symposium on Theory, Algorithmic Foundations,
  and Protocol Design for Mobile Networks and Mobile Computing, ACM, 2026, 629–630,
  doi:10.1145/3842721.3850104; arXiv preprint arXiv:2606.09022v2: Theorem 1 and Section 4.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.HeterogeneousMeanFieldSISWanted

open Domains.Biology.Epidemiology.HeterogeneousMeanFieldSIS Set Finset MeasureTheory Matrix

/-- **The quenched model has a unique equilibrium occupancy.** For `α > 0` and susceptibilities
`θ_m ∈ [0, 1]` there is exactly one `x ∈ [0, 1]` with
`x = (1/M) ∑ (α + θ_m x) / (1 + α + θ_m x)`.

Source: L. Ying, "Poster: Steady-state approximation error of heterogeneous mean-field models",
ACM, 2026, 629–630 (doi:10.1145/3842721.3850104); arXiv preprint arXiv:2606.09022v2, Section 4,
Lemma 1 and its proof. -/
theorem_wanted exists_unique_isQuenchedEquilibrium {M : ℕ} {α : ℝ} (hα : 0 < α)
    {θ : Fin M → ℝ} (hθ : ∀ m, θ m ∈ Icc (0 : ℝ) 1) :
    ∃! x, IsQuenchedEquilibrium α θ x

/-- **The annealed model has a unique equilibrium occupancy.** For `α > 0` there is exactly one
`x ∈ [0, 1]` with `x = ∫₀¹ (α + θ x) / (1 + α + θ x) dθ`.

Source: L. Ying, "Poster: Steady-state approximation error of heterogeneous mean-field models",
ACM, 2026, 629–630 (doi:10.1145/3842721.3850104); arXiv preprint arXiv:2606.09022v2, Section 4,
Lemma 1 and its proof. -/
theorem_wanted exists_unique_isAnnealedEquilibrium {α : ℝ} (hα : 0 < α) :
    ∃! x, IsAnnealedEquilibrium α x

/-- **Quenched steady-state error** (Ying, Theorem 1). For `α > 0` there is `C` such that, for
every number `M ≥ 1` of agents, all susceptibilities `θ_m ∈ [0, 1]`, every stationary distribution
`π` of the `M`-agent chain (`0 ≤ π`, `∑ π = 1`, `π ᵥ* generator α θ = 0`) and every equilibrium
occupancy `x` of the quenched model, `∑_s π(s) (X(s) - x)² ≤ C / M`, where `X(s)` is the fraction of
infected agents of `s`.

Source: L. Ying, "Poster: Steady-state approximation error of heterogeneous mean-field models",
ACM, 2026, 629–630 (doi:10.1145/3842721.3850104); arXiv preprint arXiv:2606.09022v2, Theorem 1 with
Lemmas 2–4 of Section 4. -/
theorem_wanted quenched_error {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, ∀ (M : ℕ), 1 ≤ M → ∀ (θ : Fin M → ℝ), (∀ m, θ m ∈ Icc (0 : ℝ) 1) →
      ∀ (π : Config M → ℝ) (x : ℝ), (∀ s, 0 ≤ π s) → ∑ s, π s = 1 → π ᵥ* generator α θ = 0 →
        IsQuenchedEquilibrium α θ x → ∑ s, π s * (infectedFraction s - x) ^ 2 ≤ C / M

/-- **Annealed steady-state error** (Ying, Theorem 1). For `α > 0` there is `C` such that, for
every number `M ≥ 1` of agents with independent uniform susceptibilities on `[0, 1]`, every family
`π θ` of stationary distributions of the chain with susceptibilities `θ ∈ [0, 1]^M` and the
equilibrium occupancy `x` of the annealed model, the expected squared error
`E[∑_s π_θ(s) (X(s) - x)²] ≤ C / M`.

Source: L. Ying, "Poster: Steady-state approximation error of heterogeneous mean-field models",
ACM, 2026, 629–630 (doi:10.1145/3842721.3850104); arXiv preprint arXiv:2606.09022v2, Theorem 1 with
Lemmas 2–4 of Section 4 (Lemma 4 and condition A6 for the annealed bound). -/
theorem_wanted annealed_error {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, ∀ (M : ℕ), 1 ≤ M → ∀ (π : (Fin M → ℝ) → Config M → ℝ) (x : ℝ),
      (∀ θ : Fin M → ℝ, (∀ m, θ m ∈ Icc (0 : ℝ) 1) →
        (∀ s, 0 ≤ π θ s) ∧ ∑ s, π θ s = 1 ∧ π θ ᵥ* generator α θ = 0) →
      IsAnnealedEquilibrium α x →
        ∫ θ, ∑ s, π θ s * (infectedFraction s - x) ^ 2
            ∂(Measure.pi fun _ : Fin M => volume.restrict (Icc (0 : ℝ) 1)) ≤ C / M

end WantedExt.Biology.Epidemiology.HeterogeneousMeanFieldSISWanted
