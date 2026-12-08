/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.WordSurprisalWanted
public import Mathlib.Probability.ConditionalProbability

/-! # Surprisal as relative entropy of an update over complete structures -/

@[expose] public section

namespace WantedExt.Biology.SurprisalRelativeEntropyWanted

open MeasureTheory
open WantedExt.Biology.WordSurprisalWanted
open scoped ENNReal

/-- The law over complete structures conditioned on their strings beginning with `u`.
For a positive-mass prefix this is a probability measure. -/
noncomputable def structurePrefixLaw {T V : Type*} [MeasurableSpace T]
    (P : PMF T) (y : T → List V) (u : List V) : Measure T :=
  ProbabilityTheory.cond P.toMeasure {t | u <+: y t}

/-- For countably many complete structures with an arbitrary map to finite strings, the
base-`b` relative entropy of the updated prefix law with respect to the prior prefix law equals
both the next word's surprisal under the pushforward language model and the negative base-`b`
logarithm of the ratio of prefix masses. The updated prefix has positive mass and `1 < b`.
Singletons are measurable; on a countable type this makes every subset measurable. Lists have
an implicit final end symbol. The map need not be injective, and the same `P` and `y` are used
for both prefixes, keeping extra-sentential context fixed. Divergence takes values in `ℝ≥0∞`;
Mathlib's natural-log divergence is converted to base `b` by division by `log b`.

Source: Roger Levy, "Expectation-based syntactic comprehension", Cognition 106(3) (2008),
1126–1177, Section 2.1, pp. 1130–1131, Equations (3)–(4),
https://doi.org/10.1016/j.cognition.2007.05.006. -/
public theorem_wanted surprisalRelativeEntropy_spec {T V : Type*} [Countable T]
    [MeasurableSpace T] [MeasurableSingletonClass T] (P : PMF T) (y : T → List V)
    (b : ℝ) (hb : 1 < b) (u : List V) (w : V)
    (huw : 0 < prefixProbability (P.map y) (u ++ [w])) :
    InformationTheory.klDiv (structurePrefixLaw P y (u ++ [w]))
        (structurePrefixLaw P y u) / ENNReal.ofReal (Real.log b) =
      wordSurprisal (P.map y) b u (some w) ∧
    wordSurprisal (P.map y) b u (some w) =
      ENNReal.ofReal (-Real.logb b
        (prefixProbability (P.map y) (u ++ [w]) /
          prefixProbability (P.map y) u).toReal)

end WantedExt.Biology.SurprisalRelativeEntropyWanted
