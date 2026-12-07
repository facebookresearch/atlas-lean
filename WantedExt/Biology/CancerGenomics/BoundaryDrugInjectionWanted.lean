/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.BoundaryDrugInjection

/-!
# Well-posedness, tumour elimination and optimal boundary drug injection

Morgan, Tang and Yin's results on the chemotherapy model of
`Domains.Biology.CancerGenomics.BoundaryDrugInjection`, a quasilinear reaction–diffusion system
for normal, tumour and immune cells and a drug injected through the boundary. Every statement
assumes `Model.Hypotheses` (a smooth bounded domain, positive rate constants, a Heaviside-type
switch, `0 < a₀ < 1 / b₁`, and (H1), (H3), (H4)).

* With the input bound (H2) on every finite horizon, a global nonnegative bounded weak solution
  exists; with Hölder continuous diffusivities and a locally Lipschitz consumption rate, weak
  solutions are unique (Theorem 2.3).
* With one input bound for all horizons, some global weak solution is bounded uniformly in time
  (Proposition 2.4).
* For such inputs with `‖v(t)‖_{L^∞(S)} → 0` and a global weak solution bounded uniformly in
  time, `‖U(t)‖_{L^p(Ω)} → 0` for `1 ≤ p < ∞` (Lemma 2.6). If moreover `s ≥ β > 0` and
  `I₀ ≥ ι > 0`, the immune density is eventually at least some `γ > 0` (the bound (12)), and the
  tumour density decays exponentially in `L^∞(Ω)` when `R₀ < c₂ γ` for an eventual lower bound
  `γ` of the immune density (Theorem 2.7).
* With Hölder continuous diffusivities, a horizon `t₀ > 0`, an immune source bounded by
  `A₁ < A₀`, a weight `η > 0`, levels `a₀ < ∫_Ω N₀` and `0 < b₀ < ∫_Ω I₀`, and (H6), the problem
  (P) has an optimal rate (Theorem 3.1). At an optimal rate, with growth and consumption rates
  `C¹` in the densities and a locally Lipschitz consumption rate, the linearized system
  (16)–(17) has a weak solution in every admissible direction (Theorem 3.3).

The classical regularity clause of Theorem 2.3 and the maximal attractor of Corollary 2.5 are
not stated here.

## References

* J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
  Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024):
  Theorem 2.3, Proposition 2.4, Lemma 2.6, Theorem 2.7 with the bound (12), (H5), (H6), the
  problem (P), Theorem 3.1, the linearized system (16)–(17) and Theorem 3.3.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (cylMeasure)
open Domains.Biology.CancerGenomics.BoundaryDrugInjection

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted

/-- **Global existence of nonnegative bounded weak solutions** (Morgan, Tang and Yin,
Theorem 2.3, existence). Let the model `M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀`: a smooth
bounded domain, positive rate constants, a Heaviside-type switch of width `δ`,
`0 < a₀ < 1 / b₁`, and (H1), (H3), (H4) with the constants `δ₀`, `r₀`, `R₀`, `k₀`. Let the
injection rate `v` satisfy, for every `τ > 0`, the input bound (H2) on `(0, τ)` with some
constant `A` (`Model.InputBound v τ A`). Then some state `X` is a nonnegative bounded weak
solution on `(0, τ)` for every `τ > 0` (`Model.IsGlobalWeakSolution v X`).

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024),
Theorem 2.3 and Definition 2.1. -/
public theorem_wanted exists_globalWeakSolution {n : ℕ} (M : Model n) {δ₀ r₀ R₀ k₀ : ℝ}
    (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (v : ℝ → E n → ℝ)
    (hv : ∀ τ : ℝ, 0 < τ → ∃ A : ℝ, M.InputBound v τ A) :
    ∃ X : State n, M.IsGlobalWeakSolution v X

/-- **Uniqueness of weak solutions for Hölder continuous diffusivities** (Morgan, Tang and Yin,
Theorem 2.3, uniqueness). Let the model `M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀`, let the
diffusivities be Hölder continuous in `(t, x)` (`Model.DiffusivityHolder`), and let the
consumption rate `k₂` be locally Lipschitz in the densities, uniformly in `(t, x)`
(`Model.ConsumptionLipschitz`). Let the injection rate `v` satisfy the input bound (H2) on
`(0, τ)` with a constant `A` (`Model.InputBound v τ A`). Then any two weak solutions `X`, `Y` on
`(0, τ)` for `v` (`Model.IsWeakSolution`) have the same densities `N`, `T`, `I`, `U` almost
everywhere in `Q = (0, τ) × Ω`.

The Lipschitz condition on `k₂` is added to the hypotheses of the printed statement, which asks
for Hölder continuous diffusivities.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024),
Theorem 2.3. -/
public theorem_wanted weakSolution_unique {n : ℕ} (M : Model n) {δ₀ r₀ R₀ k₀ : ℝ}
    (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (hd : M.DiffusivityHolder) (hk : M.ConsumptionLipschitz)
    (v : ℝ → E n → ℝ) {τ A : ℝ} (hv : M.InputBound v τ A) (X Y : State n)
    (hX : M.IsWeakSolution v τ X) (hY : M.IsWeakSolution v τ Y) :
    ∀ᵐ z ∂cylMeasure τ M.Ω, X.densities z.1 z.2 = Y.densities z.1 z.2

/-- **A weak solution bounded uniformly in time** (Morgan, Tang and Yin, Proposition 2.4). Let
the model `M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀`, and let the injection rate `v` and the
immune source satisfy the input bound (H2) on every `(0, τ)`, `τ > 0`, with one constant `A₁`
(`Model.InputBound v τ A₁`). Then there are a global weak solution `X` for `v`
(`Model.IsGlobalWeakSolution`) and a constant `C` such that, at every time `t ≥ 0`, every density
of `X` is at most `C` almost everywhere in `Ω` (`State.BoundedBy`).

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024),
Proposition 2.4. -/
public theorem_wanted exists_globalWeakSolution_boundedBy {n : ℕ} (M : Model n)
    {δ₀ r₀ R₀ k₀ A₁ : ℝ} (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (v : ℝ → E n → ℝ)
    (hv : ∀ τ : ℝ, 0 < τ → M.InputBound v τ A₁) :
    ∃ (X : State n) (C : ℝ), M.IsGlobalWeakSolution v X ∧ X.BoundedBy M.Ω C

/-- **Decay of the drug concentration** (Morgan, Tang and Yin, Lemma 2.6). Let the model `M`
satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀`, let the injection rate `v` and the immune source satisfy
the input bound (H2) on every `(0, τ)`, `τ > 0`, with one constant `A₁`, and let
`‖v(t)‖_{L^∞(S)} → 0` (`Model.InputVanishes`). Let `X` be a global weak solution for `v`
(`Model.IsGlobalWeakSolution`) whose densities are at most a constant `C` at every time
(`State.BoundedBy`), and let `1 ≤ p < ∞`. Then `‖U(t)‖_{L^p(Ω)} → 0` as `t → ∞`.

Of (H5) the statement takes the decay of `v`, and it takes a solution bounded uniformly in time,
as Proposition 2.4 provides.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Lemma 2.6
and (H5). -/
public theorem_wanted tendsto_eLpNorm_drug {n : ℕ} (M : Model n) {δ₀ r₀ R₀ k₀ A₁ C : ℝ}
    (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (v : ℝ → E n → ℝ)
    (hv : ∀ τ : ℝ, 0 < τ → M.InputBound v τ A₁) (hvan : M.InputVanishes v) (X : State n)
    (hX : M.IsGlobalWeakSolution v X) (hC : X.BoundedBy M.Ω C) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ⊤) :
    Tendsto (fun t => eLpNorm (X.U t) p (volume.restrict M.Ω)) atTop (𝓝 0)

/-- **Eventual positive lower bound of the immune cells** (Morgan, Tang and Yin, the bound (12)
in the proof of Theorem 2.7). Let the model `M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀`, let the
injection rate `v` and the immune source `s` satisfy the input bound (H2) on every `(0, τ)`,
`τ > 0`, with one constant `A₁`, let `‖v(t)‖_{L^∞(S)} → 0` (`Model.InputVanishes`), let
`s ≥ β` almost everywhere in `(0, τ) × Ω` for every `τ`, with `β > 0`, and let `I₀ ≥ ι`
almost everywhere in `Ω` for some `ι > 0`. Let `X` be a global weak solution for `v`
(`Model.IsGlobalWeakSolution`) whose densities are at most a constant `C` at every time
(`State.BoundedBy`). Then there are `γ > 0` and a time `t₁` such that `I(t) ≥ γ` almost
everywhere in `Ω` for every `t ≥ t₁`: `liminf_{t → ∞} inf_Ω I(t) > 0`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (H5),
Theorem 2.7 and (12). -/
public theorem_wanted immune_eventually_ge {n : ℕ} (M : Model n) {δ₀ r₀ R₀ k₀ A₁ C β : ℝ}
    (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (v : ℝ → E n → ℝ)
    (hv : ∀ τ : ℝ, 0 < τ → M.InputBound v τ A₁) (hvan : M.InputVanishes v) (hβ : 0 < β)
    (hs : ∀ τ : ℝ, ∀ᵐ z ∂cylMeasure τ M.Ω, β ≤ M.s z.1 z.2)
    (hI₀ : ∃ ι : ℝ, 0 < ι ∧ ∀ᵐ x ∂volume.restrict M.Ω, ι ≤ M.init 2 x) (X : State n)
    (hX : M.IsGlobalWeakSolution v X) (hC : X.BoundedBy M.Ω C) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ t₁ : ℝ, ∀ t, t₁ ≤ t → ∀ᵐ x ∂volume.restrict M.Ω, γ ≤ X.I t x

/-- **Exponential elimination of the tumour** (Morgan, Tang and Yin, Theorem 2.7). Let the model
`M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀`, let the injection rate `v` and the immune source `s`
satisfy the input bound (H2) on every `(0, τ)`, `τ > 0`, with one constant `A₁`, let
`‖v(t)‖_{L^∞(S)} → 0` (`Model.InputVanishes`), let `s ≥ β` almost everywhere in `(0, τ) × Ω`
for every `τ`, with `β > 0`, and let `I₀ ≥ ι` almost everywhere in `Ω` for some `ι > 0`. Let
`X` be a global weak solution for `v` (`Model.IsGlobalWeakSolution`) whose densities are at most
a constant `C` at every time (`State.BoundedBy`). Let `γ` satisfy `I(t) ≥ γ` almost everywhere
in `Ω` for every `t ≥ t₁`, for some time `t₁`, and let `R₀ < c₂ γ`. Then there are constants
`C' > 0`, `κ > 0` and a time `τ₁` such that `‖T(t)‖_{L^∞(Ω)} ≤ C' e^{-κ t}` for every
`t ≥ τ₁`.

Here `R₀` is the upper bound of all growth coefficients in `Model.Hypotheses`, so the bound
`|r₂| ≤ R₀` of (H5) holds on every time window. With `γ_I = liminf_{t → ∞} inf_Ω I(t)`, the
condition is `R₀ < R_*` with the threshold `R_* = c₂ γ_I`, since the admissible `γ` are the
numbers below `γ_I` and possibly `γ_I` itself.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (H5),
Theorem 2.7 and (12). -/
public theorem_wanted tumour_exponential_decay {n : ℕ} (M : Model n) {δ₀ r₀ R₀ k₀ A₁ C β : ℝ}
    (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (v : ℝ → E n → ℝ)
    (hv : ∀ τ : ℝ, 0 < τ → M.InputBound v τ A₁) (hvan : M.InputVanishes v) (hβ : 0 < β)
    (hs : ∀ τ : ℝ, ∀ᵐ z ∂cylMeasure τ M.Ω, β ≤ M.s z.1 z.2)
    (hI₀ : ∃ ι : ℝ, 0 < ι ∧ ∀ᵐ x ∂volume.restrict M.Ω, ι ≤ M.init 2 x) (X : State n)
    (hX : M.IsGlobalWeakSolution v X) (hC : X.BoundedBy M.Ω C) {γ : ℝ}
    (hγ : ∃ t₁ : ℝ, ∀ t, t₁ ≤ t → ∀ᵐ x ∂volume.restrict M.Ω, γ ≤ X.I t x)
    (hR : R₀ < M.rates.c₂ * γ) :
    ∃ C' κ τ₁ : ℝ, 0 < C' ∧ 0 < κ ∧ ∀ t, τ₁ ≤ t →
      eLpNorm (X.T t) ⊤ (volume.restrict M.Ω) ≤ ENNReal.ofReal (C' * Real.exp (-(κ * t)))

/-- **Existence of an optimal injection rate** (Morgan, Tang and Yin, Theorem 3.1). Let the model
`M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀` with Hölder continuous diffusivities
(`Model.DiffusivityHolder`). Fix a horizon `t₀ > 0`, constants `A₁ < A₀` such that the immune
source satisfies the input bound (H2) on `(0, t₀)` with the zero rate and the constant `A₁`
(`Model.InputBound 0 t₀ A₁`), a weight `η > 0` (the source's `λ`) and an immune level `b₀`, and
let `a₀ < ∫_Ω N₀` and `0 < b₀ < ∫_Ω I₀`. Assume (H6): some admissible rate
`v ∈ admissibleRates Ω A₀ t₀` has a weak solution on `(0, t₀)` (`Model.IsWeakSolution`) that
satisfies the mass constraints `∫_Ω N(t) ≥ a₀`, `∫_Ω I(t) ≥ b₀` on `[0, t₀]`
(`MassConstraint`). Then some admissible rate `u` with a state `X` solves the problem (P)
(`Model.IsOptimalRate A₀ t₀ η b₀ u X`).

As in the source, the level `a₀` of the switch is also the mass level of the normal cells.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Section 3,
(H6), (15), (P) and Theorem 3.1. -/
public theorem_wanted exists_isOptimalRate {n : ℕ} (M : Model n) {δ₀ r₀ R₀ k₀ : ℝ}
    (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (hd : M.DiffusivityHolder) {t₀ A₀ A₁ η b₀ : ℝ}
    (ht₀ : 0 < t₀) (hs : M.InputBound (fun _ _ => 0) t₀ A₁) (hA : A₁ < A₀) (hη : 0 < η)
    (ha₀ : M.a₀ < ∫ x in M.Ω, M.init 0 x) (hb₀ : 0 < b₀) (hb₀' : b₀ < ∫ x in M.Ω, M.init 2 x)
    (hfeas : ∃ v ∈ admissibleRates M.Ω A₀ t₀, ∃ X : State n,
      M.IsWeakSolution v t₀ X ∧ MassConstraint M.Ω M.a₀ b₀ t₀ X) :
    ∃ (u : ℝ → E n → ℝ) (X : State n), M.IsOptimalRate A₀ t₀ η b₀ u X

/-- **Linearized system at an optimal injection rate** (Morgan, Tang and Yin, Theorem 3.3). Let
the model `M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀` with Hölder continuous diffusivities
(`Model.DiffusivityHolder`), growth coefficients `rᵢ(t, x, ·)` and consumption rate
`k₂(t, x, ·)` that are `C¹` in the state point, and a consumption rate that is locally Lipschitz
in the densities, uniformly in `(t, x)` (`Model.ConsumptionLipschitz`). Fix a horizon `t₀ > 0`,
constants `A₁ < A₀` such that the immune source satisfies the input bound (H2) on `(0, t₀)` with
the zero rate and the constant `A₁` (`Model.InputBound 0 t₀ A₁`), a weight `η` and an immune
level `b₀`. Let the rate `u` with the state `X` solve the problem (P)
(`Model.IsOptimalRate A₀ t₀ η b₀ u X`), and let `v ∈ admissibleRates Ω A₀ t₀`. Then there is a
weak solution `Y` on `(0, t₀)` of the linearized system (16)–(17) at `u` and `X` in the
direction `v`, whose drug component has the boundary flux `v H(N - a₀) + u H'(N - a₀) N̂`, with
`N̂` the normal-cell component of `Y` (`Model.IsLinearizedSolution u v t₀ X Y`).

The `C¹` conditions on `rᵢ` and `k₂` and the Lipschitz condition on `k₂` are added to the
hypotheses of the printed statement; they give the derivative of the reaction vector that the
linearized system uses.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (16),
(17) and Theorem 3.3. -/
public theorem_wanted exists_isLinearizedSolution {n : ℕ} (M : Model n) {δ₀ r₀ R₀ k₀ : ℝ}
    (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (hd : M.DiffusivityHolder)
    (hr : ∀ i t x, ContDiff ℝ 1 (M.r i t x)) (hk : ∀ t x, ContDiff ℝ 1 (M.k₂ t x))
    (hkL : M.ConsumptionLipschitz) {t₀ A₀ A₁ η b₀ : ℝ} (ht₀ : 0 < t₀)
    (hs : M.InputBound (fun _ _ => 0) t₀ A₁) (hA : A₁ < A₀) {u : ℝ → E n → ℝ} {X : State n}
    (hu : M.IsOptimalRate A₀ t₀ η b₀ u X) {v : ℝ → E n → ℝ}
    (hv : v ∈ admissibleRates M.Ω A₀ t₀) :
    ∃ Y : State n, M.IsLinearizedSolution u v t₀ X Y

end WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted
