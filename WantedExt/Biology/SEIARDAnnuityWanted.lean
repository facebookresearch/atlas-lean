/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Annuity identity and level premium for SEIARD infectious-disease insurance
-/

@[expose] public section

namespace WantedExt.Biology.SEIARDAnnuityWanted

open MeasureTheory

/-- The infinite-horizon actuarial present value `∫₀^∞ e^(-δ t) (u(t) + v(t)) dt` of the
occupancy of two compartments `u, v` at force of interest `δ`, taken to be `0` when the integrand
is not integrable on `[0, ∞)`.

Zinihi, Ehrhardt and Sidi Ammi define these present values for the SEIARD fractions with a
discount rate `δ ≥ 0` (Section 3.1), over an infinite horizon in Proposition 2. -/
noncomputable def occupancyAnnuity (interest : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), Real.exp (-interest * t) * (u t + v t)

/-- The level premium `ā^(i+a) / ā^(s+e)` at force of interest `δ`: the quotient of the present
value `ā^(i+a)` of unit-rate benefits paid in states `i, a` by the present value `ā^(s+e)` of a
unit premium rate paid in states `s, e`, both `occupancyAnnuity` at `δ`, with the convention
`x / 0 = 0`. It is the equivalence-principle premium when both annuities are finite and the
premium annuity is positive.

Zinihi, Ehrhardt and Sidi Ammi define the level premium as `ā^(i+a) / ā^(s+e)` (Section 3.1). -/
noncomputable def levelPremium (interest : ℝ) (s e i a : ℝ → ℝ) : ℝ :=
  occupancyAnnuity interest i a / occupancyAnnuity interest s e

/-- **SEIARD annuity identity and level premium.** For global population-fraction trajectories
solving the six SEIARD equations, equal recovery and disease death rates in the infected
compartments, no initially removed policyholders, and positive force of interest, both
discounted occupancies are integrable and
`Ase + (1 + (γI + δI) / interest) * Aia = 1 / interest`.
Here `interest` is distinct from the disease death rates `δI,δA`. The hypotheses also take
nonnegative rates `β, α, κ, γI, γA, δI, δA` and `p ∈ [0, 1]` (`hparameters`), a positive total
population `N` (`hN`) and a positive living population `NL t` for `t ≥ 0` (`hNL`).

The population-fraction hypothesis records the nonnegativity and normalization supplied by
the source's well-posedness discussion; existence and uniqueness are not separate claims here.
The factor `N / NL t` retains the displayed normalization without specifying what `NL` counts
or requiring it to be constant. A constant normalization is obtained with a constant `NL`.

The premium refinement applies when `0 < Ase`: its denominator is positive, and the level
premium equals `interest * Aia / (1 - (interest + γI + δI) * Aia)` and balances present values.
This condition makes the premium meaningful and does not restrict the annuity identity;
the source's initial normalization also permits `Ase = 0` when everyone starts infected.

Sources: A. Zinihi, M. Ehrhardt and M. R. Sidi Ammi, "Actuarial Analysis of an Infectious
Disease Insurance Based on an SEIARD Epidemiological Model", North American Actuarial Journal
(2026), 1–22, https://doi.org/10.1080/10920277.2026.2664588.
ArXiv version: arXiv:2508.06580v1, https://doi.org/10.48550/arXiv.2508.06580, model (3)–(4),
normalized system (5)–(6), Proposition 1 and Corollary 1, and Section 3.1, Proposition 2 and
relation (7). -/
theorem_wanted annuity_identity_and_level_premium
    (β α p κ γI γA δI δA N interest : ℝ) (NL s e i a r d : ℝ → ℝ)
    (hparameters : 0 ≤ β ∧ 0 ≤ α ∧ p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ κ ∧
      0 ≤ γI ∧ 0 ≤ γA ∧ 0 ≤ δI ∧ 0 ≤ δA)
    (hN : 0 < N) (hNL : ∀ t : ℝ, 0 ≤ t → 0 < NL t)
    (hinterest : 0 < interest)
    (hs : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt s (-(β * (N / NL t) * s t * (i t + κ * a t))) t)
    (he : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt e (β * (N / NL t) * s t * (i t + κ * a t) - α * e t) t)
    (hi : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt i (p * α * e t - (γI + δI) * i t) t)
    (ha : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt a ((1 - p) * α * e t - (γA + δA) * a t) t)
    (hr : ∀ t : ℝ, 0 ≤ t → HasDerivAt r (γI * i t + γA * a t) t)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt d (δI * i t + δA * a t) t)
    (hfractions : ∀ t : ℝ, 0 ≤ t →
      0 ≤ s t ∧ 0 ≤ e t ∧ 0 ≤ i t ∧ 0 ≤ a t ∧ 0 ≤ r t ∧ 0 ≤ d t ∧
        s t + e t + i t + a t + r t + d t = 1)
    (hγ : γI = γA) (hδ : δI = δA)
    (hinitial : s 0 + e 0 + i 0 + a 0 = 1) :
    let Ase := occupancyAnnuity interest s e
    let Aia := occupancyAnnuity interest i a
    IntegrableOn (fun t : ℝ => Real.exp (-interest * t) * (s t + e t)) (Set.Ici 0) ∧
    IntegrableOn (fun t : ℝ => Real.exp (-interest * t) * (i t + a t)) (Set.Ici 0) ∧
    Ase + (1 + (γI + δI) / interest) * Aia = 1 / interest ∧
    (0 < Ase →
      0 < 1 - (interest + γI + δI) * Aia ∧
      levelPremium interest s e i a =
        interest * Aia / (1 - (interest + γI + δI) * Aia) ∧
      levelPremium interest s e i a * Ase = Aia)

end WantedExt.Biology.SEIARDAnnuityWanted
