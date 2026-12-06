/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.DrugWindowTumorControl

/-!
# Existence and penalty approximation of drug-window-constrained tumor control

Kovtanyuk, Kuttler, Koshel and Chebotarev's results on the anti-tumor therapy model of
`Domains.Biology.CancerGenomics.DrugWindowTumorControl`: on a bounded open tissue domain
`Ω ⊆ ℝⁿ` over `(0, T)`, the tumor density `y` solves `y_t - ∇ · (k ∇y) = d(s) y`, `y = 0` on `∂Ω`,
`y(0) = y₀`, driven by the drug concentration `s` of the supply `u`, `s' + M₀ s = u`, `s(0) = 0`
(`DrugWindowConcentration.drugConcentration`). Under hypotheses (i)–(ii) (`Model.Hypotheses`):

* the state equation has a unique weak solution for every supply `u ∈ L²(0, T)` (Lemma 2);
* under the window compatibility condition (6) (`Problem.WindowCompatible`), Problem (P), the
  minimization of `J(y, u) = ½ ‖y‖²_{L²(Q)} + (λ / 2) ‖u‖²_{L²(0, T)}` subject to the therapeutic
  window `s ≤ s₊` on `(0, T)` and `s ≥ s₋` on `(t₀, T)`, has a solution (Theorem 1);
* for every `ε > 0` the penalized Problem (P_ε) has a solution (Theorem 2), and under (6) its
  solutions converge, along a sequence `ε → 0⁺`, to a solution of (P) (Theorem 3);
* for `d` continuously differentiable, every solution of (P_ε) has a unique adjoint state solving
  the dual system (9)–(10), and the optimal supply is `u_ε = λ⁻¹ p₂` (Theorem 4).

The penalty approximation assumes (6) as well: its argument compares the penalized solutions
with a solution of (P), which Theorem 1 provides under (6). The statements are made for every
bounded open `Ω`, which contains the source's bounded Lipschitz domains; the conventions of the
weak formulation are those of the model's module.

## References

* A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
  anti-tumor therapy model*, arXiv:2407.08345 (2024), Lemma 2 and Theorems 1–4,
  <https://doi.org/10.48550/arXiv.2407.08345>; published in 2024 Days on Diffraction (DD),
  90–95, <https://doi.org/10.1109/dd62861.2024.10767971>. Locators refer to the arXiv version.
-/

open Real Set Filter Topology MeasureTheory
open Domains.Biology.CancerGenomics.DrugWindowConcentration
  Domains.Biology.CancerGenomics.DrugWindowTumorControl

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted

/-- **Well-posedness of the tumor-density state equation.** Let the model `M` satisfy (i)–(ii)
(`Model.Hypotheses`: `Ω ⊆ ℝⁿ` bounded and open, `k` measurable with `0 < k₀ ≤ k ≤ k₁` on `Ω`,
`y₀ ∈ L²(Ω)`, `d(s) (s - s_m) < 0` for `s ≠ s_m`, `d` Lipschitz on each `[-a, a]`, `M₀ > 0`,
`T > 0`). Then for every supply `u ∈ L²(0, T)` the state equation
`y_t - ∇ · (k ∇y) = d(s(t)) y` in `Q = (0, T) × Ω`, `y = 0` on `∂Ω`, `y(0) = y₀`, with
`s(t) = ∫₀ᵗ e^{-M₀ (t - τ)} u(τ) dτ`, has a weak solution `(y, g)` in `L²(0, T; H¹₀(Ω))`
(`Model.IsState`), and any two weak solutions agree, together with their spatial gradients, almost
everywhere on `Q`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Lemma 2,
https://doi.org/10.48550/arXiv.2407.08345. -/
public theorem_wanted existsUnique_isState {n : ℕ} (M : Model n) (hM : M.Hypotheses)
    {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo 0 M.T))) :
    (∃ y g, M.IsState u y g) ∧
      ∀ y₁ g₁ y₂ g₂, M.IsState u y₁ g₁ → M.IsState u y₂ g₂ →
        Function.uncurry y₁ =ᵐ[volume.restrict (cylinder M.Ω M.T)] Function.uncurry y₂ ∧
          Function.uncurry g₁ =ᵐ[volume.restrict (cylinder M.Ω M.T)] Function.uncurry g₂

/-- **Existence of a drug-window-constrained optimal control.** Let the problem `P` satisfy
(i)–(ii) with `λ > 0`, `s₋ > 0` and `t₀ > 0` (`Problem.Hypotheses`), and the window compatibility
condition (6), `(1 - e^{-M₀ T}) / (1 - e^{-M₀ t₀}) · s₋ ≤ s₊` (`Problem.WindowCompatible`). Then
Problem (P) has a solution: a supply `u ∈ L²(0, T)` with state `(y, g)` whose concentration
satisfies `s ≤ s₊` on `(0, T)` and `s ≥ s₋` on `(t₀, T)`, minimizing
`J(y, u) = ½ ∫_Q y² + (λ / 2) ∫_{(0, T)} u²` among all such triples (`Problem.IsOptimal`).

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 1,
https://doi.org/10.48550/arXiv.2407.08345. -/
public theorem_wanted exists_isOptimal {n : ℕ} (P : Problem n) (hP : P.Hypotheses)
    (h6 : P.WindowCompatible) :
    ∃ y g u, P.IsOptimal y g u

/-- **Existence of a penalized optimal control.** Let the problem `P` satisfy (i)–(ii) with
`λ > 0`, `s₋ > 0` and `t₀ > 0` (`Problem.Hypotheses`). Then for every `ε > 0` the penalized
Problem (P_ε) has a solution: a supply `u ∈ L²(0, T)` with state `(y, g)` minimizing
`J_ε(y, u) = J(y, u) + ε⁻¹ (∫_{(0, T)} (s - s₊)₊² + ∫_{(t₀, T)} (s₋ - s)₊²)` among all supplies in
`L²(0, T)` with a state (`Problem.IsPenaltyOptimal`).

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 2,
https://doi.org/10.48550/arXiv.2407.08345. -/
public theorem_wanted exists_isPenaltyOptimal {n : ℕ} (P : Problem n) (hP : P.Hypotheses)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y g u, P.IsPenaltyOptimal ε y g u

/-- **Penalty approximation of the drug-window-constrained optimal control.** Let the problem `P`
satisfy (i)–(ii) with `λ > 0`, `s₋ > 0` and `t₀ > 0` (`Problem.Hypotheses`) and the window
compatibility condition (6) (`Problem.WindowCompatible`). Let `(Y ε, G ε, U ε)` solve the penalized
Problem (P_ε) for every `ε > 0` (`Problem.IsPenaltyOptimal`). Then there are a sequence
`εₘ > 0` with `εₘ → 0` and a solution `(ŷ, ĝ, û)` of Problem (P) (`Problem.IsOptimal`) such that
`U εₘ → û` weakly in `L²(0, T)` (`∫_{(0, T)} U εₘ v → ∫_{(0, T)} û v` for every `v ∈ L²(0, T)`),
`Y εₘ → ŷ` strongly in `L²(Q) = L²(0, T; L²(Ω))`, and the concentrations `s_{εₘ} → ŝ` strongly in
`L²(0, T)`, where `s_ε = drugConcentration M₀ (U ε)` and `ŝ = drugConcentration M₀ û`.

Condition (6) is assumed: the argument compares `(Y ε, U ε)` with a solution of (P), which
Theorem 1 provides under (6). Without (6) the window can be empty: for `s₋ = 2`, `s₊ = 1` and
`t₀ = T / 2` no profile lies in it (`DrugWindowConcentration.not_inWindow_of_lt`), so (P) has no
admissible triple, while (P_ε) still has solutions.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 3 and its proof, with condition (6) of
Theorem 1, https://doi.org/10.48550/arXiv.2407.08345. -/
public theorem_wanted exists_tendsto_isOptimal {n : ℕ} (P : Problem n) (hP : P.Hypotheses)
    (h6 : P.WindowCompatible) (Y : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (G : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (U : ℝ → ℝ → ℝ)
    (hYGU : ∀ ε, 0 < ε → P.IsPenaltyOptimal ε (Y ε) (G ε) (U ε)) :
    ∃ ε : ℕ → ℝ, (∀ m, 0 < ε m) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ y g u, P.IsOptimal y g u ∧
        (∀ v : ℝ → ℝ, MemLp v 2 (volume.restrict (Ioo 0 P.T)) →
          Tendsto (fun m => ∫ t in Ioo 0 P.T, U (ε m) t * v t) atTop
            (𝓝 (∫ t in Ioo 0 P.T, u t * v t))) ∧
        Tendsto (fun m => ∫ p in cylinder P.Ω P.T, (Y (ε m) p.1 p.2 - y p.1 p.2) ^ 2) atTop
          (𝓝 0) ∧
        Tendsto (fun m => ∫ t in Ioo 0 P.T,
          (drugConcentration P.M₀ (U (ε m)) t - drugConcentration P.M₀ u t) ^ 2) atTop (𝓝 0)

/-- **Optimality system of the penalized tumor-control problem.** Let the problem `P` satisfy
(i)–(ii) with `λ > 0`, `s₋ > 0` and `t₀ > 0` (`Problem.Hypotheses`), and let the growth rate `d` be
continuously differentiable, as the derivative `d'` in equation (10) requires. Let `ε > 0` and let
`(y, g, u)` solve the penalized Problem (P_ε) (`Problem.IsPenaltyOptimal`), with concentration
`s = drugConcentration M₀ u`. Then there is an adjoint state `(p₁, h₁, p₂)`
(`Problem.IsAdjointState`) solving the dual system
`-p₁' + A p₁ - d(s) p₁ = -y`, `p₁(T) = 0`, and
`-p₂' + M₀ p₂ + ε⁻¹ f₁'(s) + ε⁻¹ χ(s, t) = d'(s) (y, p₁)`, `p₂(T) = 0`,
where `A = -∇ · (k ∇ ·)` with Dirichlet conditions, `f₁'(s) = 2 (s - s₊)₊`,
`χ(s, t) = -2 (s₋ - s)₊` for `t ≥ t₀` and `0` for `t < t₀`, and `(y, p₁)(t) = ∫_Ω y p₁ dx`; the
optimal supply is `u = λ⁻¹ p₂` almost everywhere on `(0, T)`; and the adjoint state is unique:
every adjoint state agrees with `(p₁, h₁)` almost everywhere on `Q` and with `p₂` on `[0, T]`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 4, equations (9) and (10),
https://doi.org/10.48550/arXiv.2407.08345. -/
public theorem_wanted exists_isAdjointState {n : ℕ} (P : Problem n) (hP : P.Hypotheses)
    (hd : ContDiff ℝ 1 P.d) {ε : ℝ} (hε : 0 < ε) {y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {u : ℝ → ℝ}
    (h : P.IsPenaltyOptimal ε y g u) :
    ∃ p₁ h₁ p₂, P.IsAdjointState ε y u p₁ h₁ p₂ ∧
      u =ᵐ[volume.restrict (Ioo 0 P.T)] (fun t => p₂ t / P.controlCost) ∧
      ∀ q₁ k₁ q₂, P.IsAdjointState ε y u q₁ k₁ q₂ →
        Function.uncurry q₁ =ᵐ[volume.restrict (cylinder P.Ω P.T)] Function.uncurry p₁ ∧
          Function.uncurry k₁ =ᵐ[volume.restrict (cylinder P.Ω P.T)] Function.uncurry h₁ ∧
          EqOn q₂ p₂ (Icc 0 P.T)

end WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted
