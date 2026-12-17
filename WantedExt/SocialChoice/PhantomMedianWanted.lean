/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.SocialChoice.PhantomMedian.Converse

/-! # The remaining direction of the anonymous phantom median characterization -/

open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.PhantomMedian

@[expose] public section

namespace WantedExt.SocialChoice.PhantomMedian

/-- On the full ordinal single-peaked domain over a nonempty closed real interval,
every strategy-proof, onto, anonymous rule is the median of the `n+1` reported
peaks and `n` fixed interval points. Peaks-only dependence is a consequence,
not an additional hypothesis. The reverse direction is already proved for
`rule` in the phantom-median library.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2; Moulin, [*On Strategy-Proofness and Single Peakedness*, §2](https://doi.org/10.1007/BF00128122).

The chapter constructs the internal phantoms from the outcomes at profiles with
endpoint peaks, then rules out gaps in the relevant one-voter option sets. The
one-voter case and the two-voter endpoint restriction are already proved. -/
theorem_wanted exists_phantoms_of_strategyProof_onto_anonymous {n : ℕ} {a b : ℝ}
    (hab : a ≤ b) (f : OrdinalSinglePeaked.Rule (Fin (n + 1)) a b)
    (hs : OrdinalSinglePeaked.Rule.IsStrategyProof f) (ho : Function.Surjective f)
    (ha : IsAnonymous f) : ∃ y : Fin n → Set.Icc a b, f = rule y

end WantedExt.SocialChoice.PhantomMedian
