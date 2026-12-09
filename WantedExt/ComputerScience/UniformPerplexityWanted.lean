/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.PerTokenPerplexity

@[expose] public section

namespace Cslib.MachineLearning.InformationTheory

open scoped ENNReal

/-- **Perplexity of a uniform next-token predictor.** Let `V` be a finite nonempty output
vocabulary including `stop`, with cardinality `k`. If a next-token predictor assigns probability
`1 / k` to every output at every history of ordinary tokens, its per-token perplexity on any
nonempty corpus of complete sentences is `k`.

Ordinary sentence tokens exclude `stop`. The sentence branch of `perTokenPerplexity` starts
with an empty history for each sentence, scores its tokens in order and then one final `stop`,
and normalizes by the positive total number of scored positions, including those stops.
A marker supplied only as initial context is incorporated in `q` and is not an output.
The result includes the stop-only vocabulary and nonempty corpora of empty sentences,
whose perplexity is `1`.

Source: Michael Collins, *Language Modeling*, §1.3.3, uniform-model example on p. 10,
https://www.cs.columbia.edu/~mcollins/lm-spring2013.pdf. -/
theorem_wanted perTokenPerplexity_uniform {V : Type*} [Fintype V] [Nonempty V]
    (q : List V → PMF V) (stop : V)
    (sentences : List (List {token : V // token ≠ stop}))
    (hsentences : sentences ≠ [])
    (huniform : ∀ (c : List {token : V // token ≠ stop}) (w : V),
      q (c.map Subtype.val) w = (Fintype.card V : ℝ≥0∞)⁻¹) :
    perTokenPerplexity q stop (.inr sentences) = some (Fintype.card V : ℝ≥0∞)

end Cslib.MachineLearning.InformationTheory

end
