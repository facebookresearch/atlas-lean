/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Finance.PathwiseSuperhedgingDistances
public import Domains.Economics.Finance.PathwiseSuperhedgingMeasure

/-! # Combining simple-strategy gains and the properties of the hit schedule -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PathwiseSuperhedging

/-- The pointwise sum of the gains of two simple strategies is itself the gain
of a simple strategy on the same continuous path space. This requires combining
and reindexing the two stopping grids without losing boundedness or measurability.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(§§2.1 and 3, electronic reprint pp. 5–6 and 11, the sum in Lemma 2.3 and merged
hitting partitions in Eq. (3))][perkowski2016pathwise]. -/
theorem_wanted gainsClosedUnderAddition (T : ℝ≥0) (d : ℕ) : GainsClosedUnderAddition T d

/-- The coordinate threshold times are stopping times even for the raw natural
filtration, using continuous paths and entrance into a closed set.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(§3, immediately before Eq. (3), electronic reprint p. 11)][perkowski2016pathwise]. -/
theorem_wanted dyadicTime_isStoppingTime (T : ℝ≥0) (d n : ℕ) (i : Fin d) (k : ℕ) :
    IsStoppingTime (naturalFiltration T d) (dyadicTime n i k)

/-- A fixed positive-scale dyadic schedule has only finitely many hits on each
continuous path on the compact trading interval. Thereafter the times are infinite.

Source: derived from the hit rule in [Perkowski and Prömel, *Pathwise stochastic integrals
for model free finance* (§3, electronic reprint p. 11)][perkowski2016pathwise] by uniform
continuity on the compact interval. -/
theorem_wanted dyadicTime_eventually_top {T : ℝ≥0} {d : ℕ} (n : ℕ) (i : Fin d)
    (ω : PricePath T d) : ∃ k, ∀ l ≥ k, dyadicTime n i l ω = ⊤

end PathwiseSuperhedging
