/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.WordSurprisal

namespace WordSurprisalTest

open WantedExt.Biology.WordSurprisalWanted
open scoped ENNReal

/-- The mass of the end symbol after `u` is the probability of the completed sentence `u`. -/
example {V : Type*} (P : PMF (List V)) (u : List V) : nextSymbolMass P u none = P u :=
  rfl

/-- The mass of a word `w` after `u` is the prefix probability of `u ++ [w]`. -/
example {V : Type*} (P : PMF (List V)) (u : List V) (w : V) :
    nextSymbolMass P u (some w) = prefixProbability P (u ++ [w]) :=
  rfl

/-- The next-symbol probability is the next-symbol mass over the prefix probability. -/
example {V : Type*} (P : PMF (List V)) (u : List V) (w : Option V) :
    nextSymbolProbability P u w = nextSymbolMass P u w / prefixProbability P u :=
  rfl

/-- The prefix probability of `u` is the mass of the sentences that begin with `u`. -/
example {V : Type*} (P : PMF (List V)) (u : List V) :
    prefixProbability P u = P.toOuterMeasure {y | u <+: y} :=
  rfl

end WordSurprisalTest
