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

/-!
# Profile-likelihood confidence sets and profile-wise prediction sets

Normalized and profile log-likelihoods, the full-likelihood and profile
confidence sets, and the full-likelihood, profile-wise and PWA prediction sets,
with the coverage-transfer proposition for the full-likelihood prediction set.
-/

@[expose] public section

namespace WantedExt.Biology.ProfileLikelihoodPredictionWanted

open MeasureTheory

/-- Normalized log-likelihood `ℓ̂(θ; y) = ℓ(θ; y) - sup ℓ(·; y)`: the log-likelihood
at `θ` minus its supremum over the parameter space. The page assumes this supremum
is finite; `sSup` totalizes the definition off that hypothesis. -/
noncomputable def normLogLik {Psi Om Y : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (th : Psi × Om) : ℝ :=
  logLik th y - sSup (Set.range (fun th' => logLik th' y))

/-- Profile log-likelihood `ℓ̂_p(ψ; y) = sup_ω ℓ̂(ψ, ω; y)`: the supremum of the
normalized log-likelihood over the nuisance parameter. -/
noncomputable def profileLogLik {Psi Om Y : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (psi : Psi) : ℝ :=
  sSup (Set.range (fun om : Om => normLogLik logLik y (psi, om)))

/-- `Ω*(ψ; y)`: the set of nuisance values attaining the profile supremum. This may
be empty or contain several tied maximizers; the profile-wise prediction set below
propagates every tied maximizer and is empty where `Ω*` is. -/
noncomputable def profileAttainers {Psi Om Y : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (psi : Psi) : Set Om :=
  {om | normLogLik logLik y (psi, om) = profileLogLik logLik y psi}

/-- Likelihood threshold `ℓ* = -Δ / 2`, where `Δ` is the `q`-quantile of the
chi-squared distribution on the relevant degrees of freedom. Mathlib has no
chi-squared distribution, so the quantile is taken as a parameter. -/
noncomputable def likThreshold (Delta : ℝ) : ℝ := -Delta / 2

/-- Full-likelihood confidence set `C_q(y) = {θ : ℓ̂(θ; y) ≥ ℓ*_p}`. -/
noncomputable def confSet {Psi Om Y : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (lstar : ℝ) : Set (Psi × Om) :=
  {th | lstar ≤ normLogLik logLik y th}

/-- Profile confidence set `C_q^ψ(y) = {ψ : ℓ̂_p(ψ; y) ≥ ℓ*_k}` for one interest
parameter. -/
noncomputable def profileConfSet {Psi Om Y : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (lstar : ℝ) : Set Psi :=
  {psi | lstar ≤ profileLogLik logLik y psi}

/-- Full-likelihood prediction set `P_q(y) = f(C_q(y))`: the image of the confidence
set under the model prediction `f`. -/
noncomputable def predSet {Psi Om Y α : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (lstar : ℝ) (f : (Psi × Om) → α) : Set α :=
  f '' confSet logLik y lstar

/-- Profile-wise prediction set `P_q^ψ(y)` for one partition `(ψ, ω)`: predictions
`f(ψ, ω)` with `ψ` in the profile confidence set and `ω` a tied profile maximizer.
This is the image of the profile confidence set only where the nuisance supremum is
attained; the source assumes that throughout. -/
noncomputable def profilePredSet {Psi Om Y α : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (lstar : ℝ) (f : (Psi × Om) → α) : Set α :=
  {z : α | ∃ psi om, psi ∈ profileConfSet logLik y lstar ∧
    om ∈ profileAttainers logLik y psi ∧ f (psi, om) = z}

/-- Profile-wise analysis (PWA) prediction set: the union over a family of interest
parameters, each member the profile-wise prediction set of one partition (for
instance all pairs of components). The partitions are heterogeneous, so the family
is given as sets. -/
def pwaPredSet {J α : Type*} (S : J → Set α) : Set α := ⋃ j, S j

/-- **Coverage transfer for the full-likelihood prediction set.** For every
data-generating parameter `th0`, the prediction set covers the true prediction at
least as often as the confidence set covers the true parameter:
`Pr_th0(f(th0) ∈ P_q) ≥ Pr_th0(th0 ∈ C_q)`. This transfers whatever coverage `C_q`
has, with no identifiability hypothesis; it gives nominal coverage `q` only where
`C_q` itself has coverage at least `q`, as Wilks' theorem provides asymptotically
under its regularity conditions. The prediction set is nonempty whenever a maximum
likelihood estimate exists, since then the estimate lies in `C_q`; this uses that
the chi-squared quantile is nonnegative (`0 ≤ DeltaP`), which the page leaves
implicit. No measurability hypothesis is needed: Mathlib measures are monotone on
all sets.

Source: M. J. Simpson and O. J. Maclaren, "Making predictions using poorly
identified mathematical models", Bulletin of Mathematical Biology (2024),
equations (8)–(10) and Sections 2.2–2.3,
https://doi.org/10.1007/s11538-024-01294-0, PMCID PMC11129983. -/
public theorem_wanted coverage_transfer {Psi Om Y α : Type*} [MeasurableSpace Y]
    (Prob : Psi × Om → Measure Y)
    (hProb : ∀ th : Psi × Om, IsProbabilityMeasure (Prob th))
    (logLik : (Psi × Om) → Y → ℝ) (f : (Psi × Om) → α) (DeltaP : ℝ)
    (th0 : Psi × Om) :
    Prob th0 {y | f th0 ∈ predSet logLik y (likThreshold DeltaP) f} ≥
      Prob th0 {y | th0 ∈ confSet logLik y (likThreshold DeltaP)} ∧
    ∀ y : Y, BddAbove (Set.range (fun th => logLik th y)) → 0 ≤ DeltaP →
      (∃ thHat, ∀ th, logLik th y ≤ logLik thHat y) →
      (predSet logLik y (likThreshold DeltaP) f).Nonempty

end WantedExt.Biology.ProfileLikelihoodPredictionWanted
