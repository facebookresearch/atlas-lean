/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Countable

public section

namespace Cslib.LanguageGeneration

def observationPrefix {U : Set String} (w : ℕ → U) (t : ℕ) : List U :=
  List.ofFn (fun i : Fin t => w i.val)

/-- **Generation in the limit.** For a countable universe `U` of strings and a countable
collection `C` of infinite subsets of `U`, specify exhaustive enumeration, generation from
a target in the limit, and generatability of the collection. Membership access is supplied
by a Boolean oracle whose answers agree with membership in each language in `C`.

An enumeration `w : ℕ → U` of `K` takes values in `K` and eventually lists every element
of `K`; repetitions are allowed. At time `t`, the ordered observation prefix is
`[w 0, ..., w (t - 1)]`, with the empty prefix at `t = 0`.
A generator `g : List U → U` generates from `K` in the limit exactly when every exhaustive
enumeration of `K` has a threshold `tStar` after which `g (observationPrefix w t)` belongs
to `K` and is absent from that observation prefix. The collection is generatable exactly
when one generator generates from every `K ∈ C` in the limit. These are defining
equivalences, with no assertion that such a successful generator exists for every `C`.
The oracle and generator are mathematical functions; no computability condition is imposed.

Sources: J. Kleinberg and S. Mullainathan,
[Language Generation in the Limit](https://arxiv.org/abs/2404.06757), NeurIPS (2024);
J. Li, V. Raman and A. Tewari,
[Generation through the Lens of Learning Theory](https://arxiv.org/abs/2410.13714), COLT (2025). -/
def_wanted generationInTheLimit (U : Set String) (C : Set (Set U))
    (hU : U.Countable) (hC : C.Countable)
    (hInfinite : ∀ K : Set U, K ∈ C → K.Infinite)
    (membershipOracle : C → U → Bool)
    (hMembershipOracle : ∀ (L : C) (x : U),
      membershipOracle L x = true ↔ x ∈ (L : Set U)) :
    { predicates :
        (Set U → (ℕ → U) → Prop) ×
        ((List U → U) → Set U → Prop) × Prop //
      let isEnumeration := predicates.1
      let generatesFrom := predicates.2.1
      let generatable := predicates.2.2
      (∀ (K : Set U) (w : ℕ → U), isEnumeration K w ↔
        (∀ n : ℕ, w n ∈ K) ∧ ∀ x : U, x ∈ K → ∃ n : ℕ, w n = x) ∧
      (∀ (g : List U → U) (K : Set U), generatesFrom g K ↔
        ∀ w : ℕ → U, isEnumeration K w →
          ∃ tStar : ℕ, ∀ t : ℕ, tStar ≤ t →
            g (observationPrefix w t) ∈ K ∧
              g (observationPrefix w t) ∉ observationPrefix w t) ∧
      (generatable ↔ ∃ g : List U → U, ∀ K : Set U, K ∈ C → generatesFrom g K) }

end Cslib.LanguageGeneration
