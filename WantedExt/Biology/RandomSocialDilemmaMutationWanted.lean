/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.RandomSocialDilemmaMutation

/-!
# Probability of three equilibria in random social dilemmas with mutation
-/

@[expose] public section

namespace WantedExt.Biology.RandomSocialDilemmaMutationWanted

open MeasureTheory Real
open Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma
open Domains.Biology.Dynamics.RandomSocialDilemmaMutation

/-- **Three-equilibrium probabilities in random social dilemmas with symmetric mutation.**
The payoffs are independent and uniform on the intervals encoded by `payoffRectangle`, and
`probEquilibria G q k` counts distinct equilibria in `[0, 1]` of the replicator–mutator model.
For `0 < q < 1/2`, the Stag Hunt and Prisoner's Dilemma probabilities of three equilibria equal
the areas of `threeEquilibriaRegion q` intersected with `stagHuntQuadrilateral q` and
`prisonersDilemmaTriangle q`, respectively, divided by `1 - 2*q`. The closed forms have
breakpoints `4/9` and `(3 - √5)/2`, and the Prisoner's Dilemma probability is at most
`q / (2*(1-q))`. For every `q > 0`, all four games satisfy `p₁ = 1 - p₂ - p₃`.

Source: M. H. Duong and T. A. Han, "Statistics of the number of equilibria in random social
dilemma evolutionary games with mutation", *The European Physical Journal B* 94 (2021), 171,
https://doi.org/10.1140/epjb/s10051-021-00181-0, Theorems 2–4, Propositions 1 and 2, Lemma 2;
preprint https://doi.org/10.48550/arXiv.2107.06025. -/
theorem_wanted probThree_randomSocialDilemma :
    (∀ q : ℝ, 0 < q → q < 1 / 2 →
      (probEquilibria .stagHunt q 3 =
          volume.real (threeEquilibriaRegion q ∩ stagHuntQuadrilateral q) / (1 - 2 * q) ∧
        (4 / 9 < q → probEquilibria .stagHunt q 3 =
          1 - q / (2 * (1 - q)) - 8 * √q * (1 - 2 * q) ^ 2 / (3 * (1 - q) ^ 3)) ∧
        (q ≤ 4 / 9 → probEquilibria .stagHunt q 3 =
          1 - q / (2 * (1 - q)) - 1 / (1 - 2 * q) *
            ((3 * √q + 2) ^ 2 * √q * (5 * (q * √q) + 3 * q ^ 2 - 9 * q - 3 * √q + 4) /
                (12 * (√q + 1) ^ 3) +
              (-27 * q ^ 3 - 18 * q ^ 2 - 32 * √(1 - 2 * q) * q + 48 * q +
                  16 * √(1 - 2 * q) - 16) / (12 * q)))) ∧
      (probEquilibria .prisonersDilemma q 3 =
          volume.real (threeEquilibriaRegion q ∩ prisonersDilemmaTriangle q) / (1 - 2 * q) ∧
        (4 / 9 < q → probEquilibria .prisonersDilemma q 3 =
          (1 - 2 * q) ^ 2 / (2 * q * (1 - q))) ∧
        ((3 - √5) / 2 < q → q ≤ 4 / 9 → probEquilibria .prisonersDilemma q 3 =
          (-16 * (√(1 - 2 * q) - 1) * (q * √q) + 2 * (q ^ 2 * √q) + 15 * q ^ 3 +
              (8 * √(1 - 2 * q) - 25) * q ^ 2 + q - 8 * √(1 - 2 * q) +
              2 * √q * (8 * √(1 - 2 * q) - 5) + 5) /
            (6 * (√q - 1) ^ 3 * (q * √q + q))) ∧
        (q ≤ (3 - √5) / 2 → probEquilibria .prisonersDilemma q 3 =
          1 / (1 - 2 * q) *
            (-(2 * (q ^ 3 + 3 * q ^ 2 + (4 * √(1 - 2 * q) - 6) * q - 2 * √(1 - 2 * q) + 2)) /
                (3 * q) - 1 / 2 * (q ^ 3 / (1 - q)))) ∧
        probEquilibria .prisonersDilemma q 3 ≤ q / (2 * (1 - q)))) ∧
    ∀ (G : SocialDilemma) (q : ℝ), 0 < q →
      probEquilibria G q 1 = 1 - probEquilibria G q 2 - probEquilibria G q 3

end WantedExt.Biology.RandomSocialDilemmaMutationWanted
