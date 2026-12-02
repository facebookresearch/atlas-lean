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

/-- **Number of profiles with exactly $k$ soulmate pairs.** For natural numbers $n$ and $k$, the
number $F(k, n)$ of preference profiles for $n$ men and $n$ women with exactly $k$ soulmate pairs
is
$$
\binom{n}{k}^2 k!\, ((n-1)!)^{2k}
\sum_{i=0}^{n-k} (-1)^i \binom{n-k}{i}^2 ((n-1)!)^{2i}\, i!\, (n!)^{2(n-k-i)}.
$$
When $k > n$ both sides are $0$.

The sum is the paper's $S(k, n)$ of Lemma 4, which counts the preferences of the people outside
the $k$ soulmate couples that create no further soulmate pair.

Source: Borodin et al., *Sequences of the Stable Matching Problem*, Journal of
Integer Sequences 27 (2024), Article 24.2.2, Theorem 6
(`jis-2024-24.2.2-thm-6`). -/
public theorem_wanted soulmate_profiles_card (n k : ℕ) :
    (Nat.card {P : PreferenceProfile n // soulmatePairCount P = k} : ℤ) =
      (n.choose k : ℤ) ^ 2 * (k ! : ℤ) * ((n - 1)! : ℤ) ^ (2 * k) *
        ∑ i ∈ range (n - k + 1),
          (-1 : ℤ) ^ i * ((n - k).choose i : ℤ) ^ 2 * ((n - 1)! : ℤ) ^ (2 * i) * (i ! : ℤ) *
            (n ! : ℤ) ^ (2 * n - 2 * k - 2 * i)

end

end StableMatchingSequences

end MetaMathlibExt
