/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.SterileInsectRemating

/-!
# Residual-fertility ceiling and critical release rate for sterile insect releases

Statements about the models of `Domains.Biology.Ecology.SterileInsectRemating`, with the basic
offspring number `ℛ(δ) > 1` of the wild population:

* `wild_forwardSystem`, `wild_extinction`, `wild_persistence`: the wild model is a forward
  dynamical system on `{A ≤ K}`, the origin is globally asymptotically stable for `ℛ < 1`, and the
  positive equilibrium is globally asymptotically stable off the invariant set `{(0, M, 0, 0)}`
  for `ℛ > 1`;
* `release_stable_of_lt_epsMax`, `release_unstable_of_epsMax_lt`: the pest-free state of the release
  model is locally asymptotically stable for every release rate if `ε < ε_max` and unstable if
  `ε > ε_max`;
* `release_positiveEquilibrium_of_epsMax_lt`: for `ε > ε_max` there is a positive equilibrium for
  every release rate;
* `release_criticalRate`: for `ε < ε_max` there is a critical release rate `Λ_crit` with no, one or
  two positive equilibria;
* `release_globallyStable`: for `ε < ε_max` and `Λ > Λ_crit` the pest-free state is globally
  asymptotically stable.

The ceiling `ε_max` is real, with `ε_max ∈ (0, 1)`, whenever `ℛ(δ) > 1`: the linearisation at the
pest-free state is stable exactly when `𝒩(δ) (G ε + F ε² / b_W) < 1` (`G = epsDenominator`,
`F = rematingTerm`), a quadratic that is `-1` at `ε = 0` and `ℛ(δ) - 1 > 0` at `ε = 1`, and
`ε_max` is its root in `(0, 1)`.

## Corrections of the source

Lemma 2 of the source states local asymptotic stability for `ε ≤ ε_max`; at `ε = ε_max` the
linearisation has a zero eigenvalue and does not decide stability, so the statement is for
`ε < ε_max`, as is the page's. Remark 2 reads `ε ℛ(0) ≤ 1` without re-mating, which is
`ε < ε_max` read with `≤`; here it is `ε ℛ(0) < 1` (`Params.epsMax_of_no_remating`).

## References

* Y. Dumont and C. F. Oliva, *On the impact of re-mating and residual fertility on the Sterile
  Insect Technique efficacy: case study with the medfly, Ceratitis capitata*, PLoS Computational
  Biology (2024), <https://doi.org/10.1371/journal.pcbi.1012052> (PMC11098522): Theorem 1,
  Lemma 2, Remark 2, Proposition 1 and Theorem 2.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.SterileInsectRematingWanted

open Filter Topology Set
open Domains.Biology.Ecology.SterileInsectRemating

/-- **The wild model is a forward dynamical system on `{A ≤ K}`.** From every state of
`{A ≤ K} ⊂ ℝ₊⁴` there is a unique solution on `[0, ∞)`, and it stays in `{A ≤ K}`.

Source: Dumont–Oliva (2024), Theorem 1. -/
theorem_wanted wild_forwardSystem (p : Params) :
    ∀ x₀ ∈ p.wildStates, ∃ z : ℝ → Fin 4 → ℝ, IsSolutionOn p.wildField z ∧ z 0 = x₀ ∧
      (∀ t, 0 ≤ t → z t ∈ p.wildStates) ∧
      ∀ z' : ℝ → Fin 4 → ℝ, IsSolutionOn p.wildField z' → z' 0 = x₀ → ∀ t, 0 ≤ t → z' t = z t

/-- **Extinction of the wild population for `ℛ < 1`.** If `ℛ(δ) < 1` the origin is globally
asymptotically stable for the wild model on `{A ≤ K}`.

Source: Dumont–Oliva (2024), Theorem 1. -/
theorem_wanted wild_extinction (p : Params) (hR : p.basicOffspring < 1) :
    IsGloballyAsymptoticallyStableOn p.wildField p.wildStates 0

/-- **Persistence of the wild population for `ℛ > 1`.** If `ℛ(δ) > 1`, the positive equilibrium
`wildEquilibrium` is globally asymptotically stable for the wild model on the states of
`{A ≤ K}` outside the invariant set `{(0, M, 0, 0) : M ≥ 0}`.

Source: Dumont–Oliva (2024), Theorem 1. -/
theorem_wanted wild_persistence (p : Params) (hR : 1 < p.basicOffspring) :
    IsGloballyAsymptoticallyStableOn p.wildField
      (p.wildStates \ {x | x 0 = 0 ∧ x 2 = 0 ∧ x 3 = 0}) p.wildEquilibrium

/-- **The pest-free state is stable below the ceiling.** Let `ℛ(δ) > 1` and `0 ≤ ε < ε_max`. For
every release rate `Λ > 0` the pest-free state `0` is locally asymptotically stable for the
release model on `{A ≤ K}` (a strong Allee effect).

Source: Dumont–Oliva (2024), Lemma 2, with `<` for `≤` (see the module doc). -/
theorem_wanted release_stable_of_lt_epsMax (p : Params) (hR : 1 < p.basicOffspring)
    (ε : ℝ) (hε : 0 ≤ ε) (hlt : ε < p.epsMax) (Λ : ℝ) (hΛ : 0 < Λ) :
    IsLocallyAsymptoticallyStableOn (p.releaseField ε Λ) p.releaseStates 0

/-- **The pest-free state is unstable above the ceiling.** Let `ℛ(δ) > 1` and `ε_max < ε ≤ 1`. For
every release rate `Λ > 0` the pest-free state `0` is not Lyapunov stable for the release model on
`{A ≤ K}`.

Source: Dumont–Oliva (2024), Lemma 2. -/
theorem_wanted release_unstable_of_epsMax_lt (p : Params) (hR : 1 < p.basicOffspring)
    (ε : ℝ) (hε : ε ≤ 1) (hgt : p.epsMax < ε) (Λ : ℝ) (hΛ : 0 < Λ) :
    ¬ IsLyapunovStableOn (p.releaseField ε Λ) p.releaseStates 0

/-- **No release size eliminates the pest above the ceiling.** Let `ℛ(δ) > 1` and
`ε_max < ε < 1`. For every release rate `Λ > 0` the release model has a positive equilibrium (all
seven coordinates positive; for `ε = 1` the classes `F_S`, `F_WS`, `F_SW` are not fed and vanish
at equilibrium).

Source: Dumont–Oliva (2024), Proposition 1. -/
theorem_wanted release_positiveEquilibrium_of_epsMax_lt (p : Params) (hR : 1 < p.basicOffspring)
    (ε : ℝ) (hε : ε < 1) (hgt : p.epsMax < ε) (Λ : ℝ) (hΛ : 0 < Λ) :
    (p.positiveEquilibria ε Λ).Nonempty

/-- **The critical release rate.** Let `ℛ(δ) > 1` and `0 ≤ ε < ε_max`. There is a critical release
rate `Λ_crit > 0` such that the release model has no positive equilibrium for `Λ > Λ_crit`, exactly
one for `Λ = Λ_crit` and exactly two for `0 < Λ < Λ_crit`.

Source: Dumont–Oliva (2024), Proposition 1. -/
theorem_wanted release_criticalRate (p : Params) (hR : 1 < p.basicOffspring) (ε : ℝ) (hε : 0 ≤ ε)
    (hlt : ε < p.epsMax) :
    ∃ Λc : ℝ, 0 < Λc ∧ (∀ Λ, Λc < Λ → p.positiveEquilibria ε Λ = ∅) ∧
      (p.positiveEquilibria ε Λc).ncard = 1 ∧
      ∀ Λ, 0 < Λ → Λ < Λc → (p.positiveEquilibria ε Λ).ncard = 2

/-- **Elimination above the critical release rate.** Let `ℛ(δ) > 1` and `0 ≤ ε < ε_max`, and let
`Λc > 0` be a release rate above which the release model has no positive equilibrium (the critical
rate of `release_criticalRate` is the least such). For every `Λ > Λc` the pest-free state is
globally asymptotically stable for the release model on `{A ≤ K}`.

Source: Dumont–Oliva (2024), Theorem 2. -/
theorem_wanted release_globallyStable (p : Params) (hR : 1 < p.basicOffspring) (ε : ℝ)
    (hε : 0 ≤ ε) (hlt : ε < p.epsMax) (Λc : ℝ) (hΛc : 0 < Λc)
    (hno : ∀ Λ, Λc < Λ → p.positiveEquilibria ε Λ = ∅) (Λ : ℝ) (hΛ : Λc < Λ) :
    IsGloballyAsymptoticallyStableOn (p.releaseField ε Λ) p.releaseStates 0

end WantedExt.Biology.Ecology.SterileInsectRematingWanted
