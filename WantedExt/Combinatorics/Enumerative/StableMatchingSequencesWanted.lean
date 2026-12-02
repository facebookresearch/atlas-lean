/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import MathlibExt.Combinatorics.Enumerative.GaleShapleyOneRound
public import MathlibExt.Combinatorics.Enumerative.StableMatchingDisjointProfiles
public import MathlibExt.Combinatorics.Enumerative.GaleShapleySameTaste
public import MathlibExt.Combinatorics.Enumerative.StableMatchingHellCouples
public import MathlibExt.Combinatorics.Enumerative.StableMatchingLatinSoulmates
public import MathlibExt.Combinatorics.Enumerative.StableMatchingOutcastProfiles
public import MathlibExt.Combinatorics.Enumerative.StableMatchingOutsiders
public import MathlibExt.Combinatorics.Enumerative.StableMatchingSequences
public import MathlibExt.Combinatorics.Enumerative.StableMatchingSoulmates

set_option autoImplicit false

namespace MetaMathlibExt

namespace StableMatchingSequences

@[expose] public section

open Finset Nat

variable {n : ℕ}

/-- **Mutually Latin profiles with $k$ soulmate pairs.** Let $n$ and $k$ be natural numbers and
let $L_n$ be the number of Latin squares of order $n$. Call the men's preferences of a preference
profile for $n$ men and $n$ women Latin when, for every position $r$, distinct men rank distinct
women at position $r$, and likewise for the women's preferences. The number of preference
profiles whose men's and women's preferences are both Latin and that have exactly $k$ soulmate
pairs is
$$\frac{L_n^2}{n!} \binom{n}{k} \sum_{i=0}^{n-k} \frac{(-1)^i (n-k)!}{i!}.$$
When $k > n$ the binomial coefficient vanishes and both sides are $0$.

Source: Borodin et al., *Sequences of the Stable Matching Problem*, Journal of
Integer Sequences 27 (2024), Article 24.2.2, Theorem 9
(`jis-2024-24.2.2-thm-9`). -/
public theorem_wanted mutually_latin_soulmate_profiles_card (n k : ℕ) :
    (Nat.card {P : PreferenceProfile n //
        (∀ r : Fin n, Function.Injective fun i => P.1 i r) ∧
          (∀ r : Fin n, Function.Injective fun j => P.2 j r) ∧ soulmatePairCount P = k} : ℚ) =
      (latinSquareCount n : ℚ) ^ 2 / (n ! : ℚ) * (n.choose k : ℚ) *
        ∑ i ∈ range (n - k + 1), (-1 : ℚ) ^ i * ((n - k)! : ℚ) / (i ! : ℚ)

end

end StableMatchingSequences

end MetaMathlibExt
