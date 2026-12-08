/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce

/-! # Bradley–Terry and Plackett–Luce preference models -/

namespace Cslib.MachineLearning

open scoped BigOperators

/-- **Preference models and reward-learning losses.** Bradley–Terry preferences are the
logistic function of reward differences. A latent reward represents a Bradley–Terry preference,
whose values lie strictly between zero and one and whose two orders sum to one. Plackett–Luce
extends this model to a normalized distribution on rankings and reduces to it for two responses.
The empirical loss is the negative mean log preference. The population loss is the negative
expectation of the preference-weighted log Bradley–Terry probability, with the two responses
drawn independently from the policy conditional on the prompt.

Ranking positions use `Fin K`, starting at zero, and response values may repeat. The dataset
is indexed by `Fin N` with `NeZero N`, preserving repeated observations. Finiteness is required
only for the population clause; its probability mass functions ensure nonempty prompt and
response types. Measurable singletons supply the discrete measurable structure needed by
`PMF.expect`. Population preferences may be any probabilities in `[0,1]`.

Sources: the pairwise model and latent reward are those of R. Rafailov et al., *Direct Preference
Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023,
doi:10.52202/075280-2338, Section 3, equation (1). The strict bounds and swap identity follow
from its exponential ratio. The ranking product and two-response reduction are Appendix A.3;
positivity and normalization express that product as a probability law. The empirical loss is
Section 3, equation (2).

The population clause is M. Gheshlaghi Azar et al., *A General Theoretical Paradigm to Understand
Learning from Human Preferences*, AISTATS 2024, PMLR 238, Section 3.1.1, equations (1) and (2),
Section 4.2, and Appendix B. Section 2 supplies finite prompts and responses and independent
conditional draws: https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html. -/
public theorem_wanted bradley_terry_plackett_luce_models {X Y : Type*} (r : X × Y → ℝ) :
    (∀ (x : X) (y₁ y₂ : Y),
      bradleyTerry r x y₁ y₂ =
          Real.exp (r (x, y₁)) / (Real.exp (r (x, y₁)) + Real.exp (r (x, y₂))) ∧
        bradleyTerry r x y₁ y₂ = Real.sigmoid (r (x, y₁) - r (x, y₂))) ∧
    (∀ p : X → Y → Y → ℝ,
      (FollowsBradleyTerry p ↔ ∃ rStar : X × Y → ℝ, p = bradleyTerry rStar) ∧
        (FollowsBradleyTerry p → ∀ (x : X) (y₁ y₂ : Y),
          p x y₁ y₂ ∈ Set.Ioo 0 1 ∧ p x y₁ y₂ + p x y₂ y₁ = 1)) ∧
    (∀ (K : ℕ) (x : X) (y : Fin K → Y),
      (∀ τ : Equiv.Perm (Fin K),
        plackettLuce r x y τ =
            ∏ k, Real.exp (r (x, y (τ k))) /
              ∑ j ∈ Finset.Ici k, Real.exp (r (x, y (τ j))) ∧
          0 < plackettLuce r x y τ) ∧
        ∑ τ : Equiv.Perm (Fin K), plackettLuce r x y τ = 1) ∧
    (∀ (x : X) (y : Fin 2 → Y) (τ : Equiv.Perm (Fin 2)),
      plackettLuce r x y τ = bradleyTerry r x (y (τ 0)) (y (τ 1))) ∧
    (∀ (N : ℕ) [NeZero N] (D : Fin N → X × Y × Y),
      bradleyTerryLoss r D =
          -𝔼 i, Real.log (Real.sigmoid (r ((D i).1, (D i).2.1) - r ((D i).1, (D i).2.2))) ∧
        bradleyTerryLoss r D =
          -(∑ i, Real.log (Real.sigmoid
            (r ((D i).1, (D i).2.1) - r ((D i).1, (D i).2.2)))) / N ∧
        bradleyTerryLoss r D =
          -𝔼 i, Real.log (bradleyTerry r (D i).1 (D i).2.1 (D i).2.2)) ∧
    (∀ [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
      [MeasurableSpace Y] [MeasurableSingletonClass Y]
      (ρ : PMF X) (μ : X → PMF Y) (p : X → Y → Y → ℝ),
      (∀ (x : X) (y y' : Y), p x y y' ∈ Set.Icc 0 1) →
        bradleyTerryPopulationLoss ρ μ p r =
          -ρ.expect fun x => (μ x).expect fun y => (μ x).expect fun y' =>
            p x y y' * Real.log (Real.sigmoid (r (x, y) - r (x, y'))))

end Cslib.MachineLearning
