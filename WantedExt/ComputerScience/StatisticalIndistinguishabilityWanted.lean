/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.StatisticalIndistinguishability

@[expose] public section

namespace Cslib.Crypto.Framework

open Cslib.Complexity.Classes (Negligible)
open MathlibExt.Probability.TotalVariationDistance (totalVariationDist)

/-- **Statistical indistinguishability of distribution ensembles.** Two ensembles on finite
bit strings are statistically indistinguishable exactly when one rational negligible error
function bounds the probability difference for every index and every event. Equivalently,
the total variation distance of their induced probability measures is a negligible advantage,
meaning it has a rational negligible majorant.

There is no bound on support sizes or string lengths. Measurable singletons make every subset
of the countable bit-string space measurable, so the total variation supremum covers all events.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
§3.11, Definitions 3.5–3.6 and Theorem 3.10, with the event supremum extending the finite-space
formulation; O. Goldreich, *Foundations of Cryptography*, Volume 1: *Basic Tools* (2001), §2.2. -/
theorem_wanted statisticalIndistinguishability
    (m : MeasurableSpace (List Bool)) [@MeasurableSingletonClass (List Bool) m]
    (X Y : ℕ → PMF (List Bool)) :
    letI : MeasurableSpace (List Bool) := m
    (StatisticallyIndistinguishable X Y ↔
      ∃ ε : ℕ → ℚ, Negligible ε ∧
        ∀ n (E : Set (List Bool)),
          ((X n).toOuterMeasure E).toReal ≤ ((Y n).toOuterMeasure E).toReal + (ε n : ℝ)) ∧
    (StatisticallyIndistinguishable X Y ↔
      NegligibleAdv (fun n => totalVariationDist (X n).toMeasure (Y n).toMeasure))

end Cslib.Crypto.Framework

end
