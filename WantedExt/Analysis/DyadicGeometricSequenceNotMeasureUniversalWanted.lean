/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

open MeasureTheory

namespace MathlibExt.Analysis.DyadicGeometricSequenceNotMeasureUniversalWanted

/-- There exists a measurable set of positive Lebesgue measure containing
no nontrivial affine copy of the dyadic geometric sequence. -/
def conjecture : Prop :=
  ∃ E : Set ℝ,
    MeasurableSet E ∧
    0 < volume E ∧
    ∀ scale shift : ℝ, scale ≠ 0 →
      ¬ ∀ n : ℕ,
        scale * (1 / (2 : ℝ) ^ n) + shift ∈ E

/--
Claimed to hold (unrefereed): Exact implication, and named experts (Yavicoli works on this conjecture) wrote
out and checked the proof; no Lean. This records external mathematics; no external Lean proof
was replayed or imported by this migration. Source: OpenAI, "The geometric case of the Erdos
similarity conjecture" (Oct 5 2026); "The dyadic case..." (Sep 25 2026),
https://github.com/openai/math/blob/main/preprints/The-geometric-case-of-the-Erdos-similarity-conjecture-October-5-2026/geometric-erdos-similarity.pdf;
Iosevich, Yavicoli, "The geometric case of the Erdos similarity conjecture: a human exposition
of the OpenAI proof", arXiv:2611.02454, https://arxiv.org/abs/2611.02454; B. Grechuk blog, Nov
19 2026, https://functor.network/user/3333/entry/2084. Moved from
`OpenConjectures/Analysis/DyadicGeometricSequenceNotMeasureUniversal`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Analysis.DyadicGeometricSequenceNotMeasureUniversalWanted
