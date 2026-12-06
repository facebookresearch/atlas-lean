/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.TraceReconstruction

public section

open scoped BigOperators ENNReal NNReal
open MathlibExt.InformationTheory.TraceReconstruction

namespace InformationTheory

/-- Specification of the binary deletion experiment and its uniform sample budget.
A word is `Fin n → Bool`; observations contain only retained symbols in increasing
index order. Independent masks retain each bit with probability `1 - q`. An estimator
assigns a probability law on length-`n` guesses to each tuple of observed lists;
success means reporting the exact hidden word. The budget is the infimum of natural
sample counts admitting one estimator with success at least `s` for every word,
with value infinity if there is no such count.

The page's real condition `0 ≤ q ≤ 1` is represented equivalently by `q : ℝ≥0`
and `hq : q ≤ 1`; `s : ℝ≥0∞` is the nonnegative success threshold.
Source: [OpenAI, TraceReconstruction, definitions, lines 10–57]
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TraceReconstruction.lean#L10-L57). -/
theorem_wanted binaryDeletionExperiment (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1) (s : ℝ≥0∞) :
    (∀ (word keep : Fin n → Bool),
      traceOfMask word keep =
        (List.finRange n).filterMap fun i => if keep i then some (word i) else none) ∧
    (∀ keep : Fin n → Bool,
      maskLaw n q hq keep = ∏ i, ((cond (keep i) (1 - q) q : ℝ≥0) : ℝ≥0∞)) ∧
    (∀ word : Fin n → Bool,
      traceLaw q hq word = (maskLaw n q hq).map (traceOfMask word)) ∧
    (∀ (m : ℕ) (word : Fin n → Bool) (z : Fin m → List Bool),
      traceExperiment m q hq word z = ∏ j, traceLaw q hq word (z j)) ∧
    (∀ m : ℕ, Estimator n m = ((Fin m → List Bool) → PMF (Fin n → Bool))) ∧
    (∀ (m : ℕ) (estimate : Estimator n m) (word : Fin n → Bool),
      reconstructionSuccess q hq estimate word =
        ((traceExperiment m q hq word).bind estimate) word) ∧
    (∀ m : ℕ, SufficientBudget n q hq s m ↔
      ∃ estimate : Estimator n m, ∀ word : Fin n → Bool,
        s ≤ reconstructionSuccess q hq estimate word) ∧
    sampleComplexity n q hq s =
      sInf {k : ℝ≥0∞ | ∃ m : ℕ, SufficientBudget n q hq s m ∧ k = (m : ℝ≥0∞)} ∧
    ((¬ ∃ m : ℕ, SufficientBudget n q hq s m) → sampleComplexity n q hq s = ⊤)

end InformationTheory
