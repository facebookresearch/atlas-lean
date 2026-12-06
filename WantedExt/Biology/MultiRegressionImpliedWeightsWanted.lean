/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Causality.MultiRegressionImpliedWeights

/-!
# Implied weights of two-regression imputation
-/

@[expose] public section

namespace WantedExt.Biology.MultiRegressionImpliedWeightsWanted

open Matrix Finset
open MathlibExt.Probability.Causality.RegressionImpliedWeights

/-- Separate ordinary least squares regressions on treated units `S` and controls `Sᶜ`
give the MRI weighted-outcome formulas for ATE, ATT and CATE. Both groups are nonempty,
the unit and covariate types are finite, and the centered scatter matrices are invertible.
Here `covariateScatter` is the unnormalized scaled covariance matrix of the source.
The fits minimize `mriRSS`, and their affine predictions are `θ.1 + θ.2 ⬝ᵥ x`.

The weights `mriWeight S X x i` depend only on the treatment set, covariates and profile;
the same weights serve every outcome vector. They sum to one within each group at every
profile. If the group-size-scaled scatter matrices agree, the URI weights equal the MRI
weights at the pooled mean. ATT is stated both as an average of imputed effects and as
the observed treated mean minus the mean imputed control outcome.

Source: A. Chattopadhyay and J. R. Zubizarreta, *On the implied weights of linear regression
for causal inference*, Biometrika 110 (2023), 615–629, Section 3, Proposition 2 and the
remarks after it, https://doi.org/10.1093/biomet/asac058. -/
theorem_wanted multiregression_implied_weights {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : Finset ι) (X : ι → κ → ℝ) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (ht : IsUnit (covariateScatter S X)) (hc : IsUnit (covariateScatter Sᶜ X)) :
    (∀ Y : ι → ℝ, (∃! θ : ℝ × (κ → ℝ), ∀ θ', mriRSS S X Y θ ≤ mriRSS S X Y θ') ∧
      ∃! θ : ℝ × (κ → ℝ), ∀ θ', mriRSS Sᶜ X Y θ ≤ mriRSS Sᶜ X Y θ') ∧
    (∀ (Y : ι → ℝ) (θt θc : ℝ × (κ → ℝ)), (∀ θ', mriRSS S X Y θt ≤ mriRSS S X Y θ') →
      (∀ θ', mriRSS Sᶜ X Y θc ≤ mriRSS Sᶜ X Y θ') →
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, (θt.1 + θt.2 ⬝ᵥ X i - (θc.1 + θc.2 ⬝ᵥ X i)) =
          ∑ i ∈ S, mriWeight S X (pooledMean X) i * Y i -
            ∑ i ∈ Sᶜ, mriWeight S X (pooledMean X) i * Y i ∧
        (#S : ℝ)⁻¹ * ∑ i ∈ S, (θt.1 + θt.2 ⬝ᵥ X i - (θc.1 + θc.2 ⬝ᵥ X i)) =
          (#S : ℝ)⁻¹ * ∑ i ∈ S, Y i - ∑ i ∈ Sᶜ, mriWeight S X (covariateMean S X) i * Y i ∧
        (#S : ℝ)⁻¹ * ∑ i ∈ S, (Y i - (θc.1 + θc.2 ⬝ᵥ X i)) =
          (#S : ℝ)⁻¹ * ∑ i ∈ S, Y i - ∑ i ∈ Sᶜ, mriWeight S X (covariateMean S X) i * Y i ∧
        ∀ x : κ → ℝ, θt.1 + θt.2 ⬝ᵥ x - (θc.1 + θc.2 ⬝ᵥ x) =
          ∑ i ∈ S, mriWeight S X x i * Y i - ∑ i ∈ Sᶜ, mriWeight S X x i * Y i) ∧
    (∀ x : κ → ℝ, ∑ i ∈ S, mriWeight S X x i = 1 ∧ ∑ i ∈ Sᶜ, mriWeight S X x i = 1) ∧
    ((#S : ℝ) • covariateScatter S X = (#Sᶜ : ℝ) • covariateScatter Sᶜ X →
      ∀ i, uriWeight S X i = mriWeight S X (pooledMean X) i)

end WantedExt.Biology.MultiRegressionImpliedWeightsWanted
