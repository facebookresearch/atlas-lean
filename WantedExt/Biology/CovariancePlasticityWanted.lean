/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.Covariance
public import Domains.Biology.Neuroscience.OjaRuleTendstoOja
public import Domains.Biology.Neuroscience.OjaRuleExponentiallyStableOja

@[expose] public section

namespace WantedExt.Biology.CovariancePlasticityWanted

open MeasureTheory Matrix Filter Topology
open WantedExt.Biology.Neuroscience.OjaRuleWanted (ojaField IsOjaSolution IsTopEigenvector)

/-- The matrix of pairwise covariances of the input coordinates. -/
noncomputable def inputCovariance {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ProbabilityTheory.covariance (fun ω => u ω i) (fun ω => u ω j) μ

/-- The averaged covariance-rule drift `∫ ω, ((w ⬝ᵥ u ω) - ∫ η, w ⬝ᵥ u η ∂μ) • u ω ∂μ`: the
mean under `μ` of the input `u` times the mean-centered activity of the linear neuron with
weights `w`. -/
noncomputable def covarianceDrift {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  ∫ ω, ((w ⬝ᵥ u ω) - ∫ η, w ⬝ᵥ u η ∂μ) • u ω ∂μ

/-- `w` solves the Oja-normalized covariance rule `τ w'(t) = D (w t) - (w t ⬝ᵥ D (w t)) • w t`
at every time `t ≥ 0`, where `D = covarianceDrift μ u`. -/
def IsCovarianceOjaSolution {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) (τ : ℝ) (w : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∃ d : Fin n → ℝ, HasDerivAt w d t ∧
    τ • d = covarianceDrift μ u (w t) -
      ((w t) ⬝ᵥ covarianceDrift μ u (w t)) • w t

/-- **Covariance plasticity and principal-component alignment.** For a square-integrable
input on a probability space, its covariance matrix is symmetric positive semidefinite.
The mean of the linear neuron's activity is the weight dotted with the input mean.
Centering the postsynaptic activity alone or both activities gives the same averaged
drift, equal to the covariance matrix times the weight. Oja normalization gives `ojaField`;
for `τ > 0`, the change of time `t = τ * s` gives exactly `IsOjaSolution`.

If the covariance has a simple strictly positive top eigenvalue with unit eigenvector `c`,
every global trajectory with positive initial projection converges to `c`, and every one
with negative initial projection converges to `-c`. Both equilibria have uniform local
exponential decay, with physical-time factor `exp (-κ * t / τ)`. Distances use the product
sup norm, equivalent to the Euclidean norm in finite dimension. `MemLp u 2 μ` includes the
almost-everywhere strong measurability needed for these expectations; no existence or
uniqueness of trajectories is asserted.

Sources: T. J. Sejnowski, "Storing covariance with nonlinearly interacting neurons",
J. Math. Biol. 4 (1977), 303–321, https://doi.org/10.1007/BF00275079;
E. Oja, "A simplified neuron model as a principal component analyzer",
J. Math. Biol. 15 (1982), 267–273, https://doi.org/10.1007/BF00275687;
P. Dayan and L. F. Abbott, Theoretical Neuroscience (2001), Ch. 8, §8.2,
https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/. -/
theorem_wanted covariance_plasticity {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → Fin n → ℝ)
    (hu : MemLp u 2 μ) :
    let m := ∫ ω, u ω ∂μ
    let C := inputCovariance μ u
    C = (fun i j => ∫ ω, (u ω i - m i) * (u ω j - m j) ∂μ) ∧
    C.IsSymm ∧ C.PosSemidef ∧
    (∀ w : Fin n → ℝ,
      (∫ ω, w ⬝ᵥ u ω ∂μ) = w ⬝ᵥ m ∧
      (∫ ω, ((w ⬝ᵥ u ω) - ∫ η, w ⬝ᵥ u η ∂μ) • (u ω - m) ∂μ) =
        covarianceDrift μ u w ∧
      covarianceDrift μ u w = C *ᵥ w ∧
      covarianceDrift μ u w - (w ⬝ᵥ covarianceDrift μ u w) • w = ojaField C w) ∧
    (∀ τ : ℝ, 0 < τ →
      (∀ w : ℝ → Fin n → ℝ,
        IsCovarianceOjaSolution μ u τ w ↔ IsOjaSolution C (fun s => w (τ * s))) ∧
      (∀ (lam : ℝ) (c : Fin n → ℝ), IsTopEigenvector C lam c →
        (∀ w : ℝ → Fin n → ℝ, IsCovarianceOjaSolution μ u τ w →
          (0 < w 0 ⬝ᵥ c → Tendsto w atTop (𝓝 c)) ∧
          (w 0 ⬝ᵥ c < 0 → Tendsto w atTop (𝓝 (-c)))) ∧
        (∃ δ > 0, ∃ K > 0, ∃ κ > 0,
          ∀ w : ℝ → Fin n → ℝ, IsCovarianceOjaSolution μ u τ w →
            (‖w 0 - c‖ < δ → ∀ t, 0 ≤ t →
              ‖w t - c‖ ≤ K * Real.exp (-κ * t / τ) * ‖w 0 - c‖) ∧
            (‖w 0 + c‖ < δ → ∀ t, 0 ≤ t →
              ‖w t + c‖ ≤ K * Real.exp (-κ * t / τ) * ‖w 0 + c‖))))

end WantedExt.Biology.CovariancePlasticityWanted
