/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.WordSurprisal

/-! # Surprisal of a word in its context -/

@[expose] public section

namespace WantedExt.Biology.WordSurprisalWanted

open scoped ENNReal

/-- For a probability distribution on finite sentences over a countable vocabulary, the empty
prefix has probability one. After a positive-probability prefix, the next-symbol probability is
its extension mass divided by the prefix mass, with termination using the completed sentence's
mass. Surprisal in any real base `b > 1` is the extended nonnegative value `-log_b P(w | u)`,
with infinity at probability zero. At base two it is `InformationTheory.surprisal`, in bits.
Sentences are lists with an implicit final end symbol, including the empty list; next symbols
are `Option V`, whose `none` constructor is distinct from every vocabulary symbol `some w`.

Sources: John Hale, "A Probabilistic Earley Parser as a Psycholinguistic Model" (2001),
Sections 1 and 4, https://doi.org/10.3115/1073336.1073357;
Roger Levy, "Expectation-based syntactic comprehension" (2008), Section 2, Equation (2),
https://doi.org/10.1016/j.cognition.2007.05.006;
John Hale, "Information-theoretical complexity metrics" (2016), Sections 4.2 and 5.1,
https://doi.org/10.1111/lnc3.12196. -/
public theorem_wanted wordSurprisal_spec {V : Type*} [Countable V] (P : PMF (List V))
    (b : ℝ) (hb : 1 < b) (u : List V) (hu : 0 < prefixProbability P u) (w : Option V) :
    prefixProbability P [] = 1 ∧
    nextSymbolProbability P u w ≤ 1 ∧
    (nextSymbolProbability P u w ≠ 0 →
      0 ≤ -Real.logb b (nextSymbolProbability P u w).toReal) ∧
    wordSurprisal P b u w =
      (if nextSymbolProbability P u w = 0 then ∞
       else ENNReal.ofReal (-Real.logb b (nextSymbolProbability P u w).toReal)) ∧
    wordSurprisal P 2 u w = InformationTheory.surprisal (nextSymbolProbability P u w)

end WantedExt.Biology.WordSurprisalWanted
