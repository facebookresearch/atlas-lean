/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FiniteEntropy
public import Mathlib.Data.List.Infix

/-! # Surprisal of a word in its context

The prefix probability of a word string under a distribution on finite sentences, the mass of
each possible next symbol, the next-symbol probability, and the surprisal of the next symbol in
a given base. -/

@[expose] public section

namespace WantedExt.Biology.WordSurprisalWanted

open scoped ENNReal

/-- The prefix probability of a word string `u` under a distribution `P` on finite sentences: the
total probability of the sentences that begin with `u`, `u` itself included. A list represents a
sentence with its final end symbol implicit. -/
noncomputable def prefixProbability {V : Type*} (P : PMF (List V)) (u : List V) : ℝ≥0∞ :=
  P.toOuterMeasure {y | u <+: y}

/-- The mass of each possible next symbol after the prefix `u`: for the end symbol (`none`), the
probability `P u` of the completed sentence `u`; for a word `w` (`some w`), the prefix probability
of `u` followed by `w`. -/
noncomputable def nextSymbolMass {V : Type*} (P : PMF (List V)) (u : List V) :
    Option V → ℝ≥0∞
  | none => P u
  | some w => prefixProbability P (u ++ [w])

noncomputable def nextSymbolProbability {V : Type*} (P : PMF (List V)) (u : List V)
    (w : Option V) : ℝ≥0∞ :=
  nextSymbolMass P u w / prefixProbability P u

/-- The surprisal in base `b` of the next symbol `w` after the prefix `u`: the surprisal in bits of
the next-symbol probability `P(w | u)`, the mass of `w` after `u` divided by the prefix probability
of `u`, divided by `log₂ b`. Intended for `1 < b`. -/
noncomputable def wordSurprisal {V : Type*} (P : PMF (List V)) (b : ℝ) (u : List V)
    (w : Option V) : ℝ≥0∞ :=
  InformationTheory.surprisal (nextSymbolProbability P u w) /
    ENNReal.ofReal (Real.logb 2 b)

end WantedExt.Biology.WordSurprisalWanted
