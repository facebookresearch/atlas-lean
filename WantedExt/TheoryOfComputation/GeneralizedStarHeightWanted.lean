/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.GeneralizedRegularExpression

/-!
# Generalized star height at most three
-/

@[expose] public section

namespace Cslib.GeneralizedStarHeightWanted

open Cslib.Language

/-- Every language accepted by a deterministic finite automaton over a finite alphabet
is denoted by a generalized regular expression over that alphabet with star height at most
three. The alphabet may be empty. Height and denotation use `GenRegExp.starHeight` and
`GenRegExp.denote`, with complements relative to all words over the alphabet.

Source: OpenAI, `GeneralizedStarHeight.lean`, syntax, denotation, height and `main`:
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GeneralizedStarHeight.lean#L9-L44. -/
public theorem_wanted hasGenHeightLe_three {α : Type*} [Finite α]
    {L : Language α} (hL : L.IsRegular) : HasGenHeightLe L 3

end Cslib.GeneralizedStarHeightWanted
