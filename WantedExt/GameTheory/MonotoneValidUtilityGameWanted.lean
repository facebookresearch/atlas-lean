/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.GameTheory.UtilityGame
public import MathlibExt.GameTheory.NoRegretDynamics
public import MathlibExt.GameTheory.PriceOfAnarchy

/-! # Welfare guarantees for monotone valid utility games -/

open MathlibExt.GameTheory.NoRegretDynamics (IsCoarseCorrelatedEq)
open MathlibExt.GameTheory.PriceOfAnarchy (mixedNashEquilibria)

namespace Cslib.GameTheory.UtilityGame

/-- In a finite-player valid utility game with monotone social value on the available
choices, the value of any comparison profile `o` is at most twice the value of any pure
Nash equilibrium. The same bound uses expected social value for each product distribution
of a mixed Nash equilibrium and for each exact coarse correlated equilibrium. Both
distribution predicates use costs equal to the negatives of the players' payoffs;
the welfare being averaged is the value of the set of selected elements, not necessarily
the sum of payoffs.

Source: [É. Tardos and T. Wexler, *Network Formation Games and the Potential Function Method*
(§§19.4.3–19.4.4, Theorem 19.19)][tardos2007network] for the model and pure bound;
[T. Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (§2.3.2, Example 2.6,
(8)–(10); §3.1, (15); §4.1, Remark 4.4 at zero error)][roughgarden2015intrinsic] for the
extension to distributions. Roughgarden assumes a nonnegative set function and does not
state the extension without that assumption on all sets. -/
theorem_wanted profileValue_le_twice_equilibrium {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq A] (G : UtilityGame ι A) (hvalid : G.IsValid) (hmono : G.IsMonotone)
    (o : G.Profile) :
    let cost := fun i s => -G.toStrategicGame.payoff i s
    (∀ s : G.Profile, G.toStrategicGame.IsNash s → G.profileValue o ≤ 2 * G.profileValue s) ∧
    (∀ μ : G.Profile → ℝ, μ ∈ mixedNashEquilibria cost →
      G.profileValue o ≤ 2 * ∑ s, μ s * G.profileValue s) ∧
    (∀ μ : G.Profile → ℝ, IsCoarseCorrelatedEq cost μ 0 →
      G.profileValue o ≤ 2 * ∑ s, μ s * G.profileValue s)

end Cslib.GameTheory.UtilityGame
