/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Domains.Biology.ProfileLikelihoodPrediction

/-!
# Profile-likelihood confidence sets and profile-wise prediction sets

Profile log-likelihoods, the profile confidence sets, and the profile-wise
prediction sets. The normalized log-likelihood and the full-likelihood
confidence and prediction sets are defined in
`Domains.Biology.ProfileLikelihoodPrediction`, and the coverage-transfer
proposition is proved there.
-/

@[expose] public section

namespace WantedExt.Biology.ProfileLikelihoodPredictionWanted

open MeasureTheory

/-- Profile log-likelihood `ℓ̂_p(ψ; y) = sup_ω ℓ̂(ψ, ω; y)`: the supremum of the
normalized log-likelihood over the nuisance parameter. -/
noncomputable def profileLogLik {Psi Om Y : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (psi : Psi) : ℝ :=
  sSup (Set.range (fun om : Om => normLogLik logLik y (psi, om)))

/-- `Ω*(ψ; y)`: the set of nuisance values attaining the profile supremum. -/
noncomputable def profileAttainers {Psi Om Y : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (psi : Psi) : Set Om :=
  {om | normLogLik logLik y (psi, om) = profileLogLik logLik y psi}

/-- Profile confidence set `C_q^ψ(y) = {ψ : ℓ̂_p(ψ; y) ≥ ℓ*_k}` for one interest
parameter. -/
noncomputable def profileConfSet {Psi Om Y : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (lstar : ℝ) : Set Psi :=
  {psi | lstar ≤ profileLogLik logLik y psi}

/-- Profile-wise prediction set `P_q^ψ(y)` for one partition `(ψ, ω)`: predictions
`f(ψ, ω)` with `ψ` in the profile confidence set and `ω` a tied profile maximizer. -/
noncomputable def profilePredSet {Psi Om Y α : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (lstar : ℝ) (f : (Psi × Om) → α) : Set α :=
  {z : α | ∃ psi om, psi ∈ profileConfSet logLik y lstar ∧
    om ∈ profileAttainers logLik y psi ∧ f (psi, om) = z}

end WantedExt.Biology.ProfileLikelihoodPredictionWanted
