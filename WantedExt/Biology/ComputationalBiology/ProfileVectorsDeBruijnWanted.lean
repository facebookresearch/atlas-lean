/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn

/-!
# Quasipolynomial counts of ℓ-gram profile vectors

Kiah, Puleo and Milenkovic count the profile vectors of words whose `ℓ`-grams lie in a set `S`
of allowed `ℓ`-grams through the restricted de Bruijn graph `D(S)` and Ehrhart theory. The words,
profiles, graph and integer point sets are those of
`Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn`: the gram length is `ℓ = k + 1`, a
word of length `n` has `N = n - ℓ + 1 = n - k` gram positions, and every count here is a function
of the word length `n` through `N = n - k`.

The statements assume that `S` is nonempty and that `D(S)` is strongly connected.

* `card_posSolutions_nonnegSolutions_isQuasiPolynomial` (Theorem 3.3): for `n > ℓ`, the counts
  `|𝓔(n;S)|` and `|𝓕(n;S)|` are quasipolynomials in `n` of degree `|S| - |V(S)|` with a common
  period dividing the least common multiple `λ` of the cycle lengths of `D(S)`.
* `card_closedProfiles_isThetaPrime` (Theorem 3.3): `|p𝓠̄(n;S)| = Θ'(n ^ (|S| - |V(S)|))`.
* `card_profiles_isThetaPrime`, `card_profilesFrom_isThetaPrime`,
  `card_profilesTo_isThetaPrime` and `card_profilesFromTo_self_isThetaPrime` (Corollary 3.4):
  the same order for all words, for words with a prescribed first node `z ∈ V(S)`, with a
  prescribed last node `z' ∈ V(S)`, and with prescribed equal first and last nodes `z ∈ V(S)`.
* `card_profiles_univ_isThetaPrime`: for the set of all `ℓ`-grams over `q ≥ 1` letters the order
  is `n ^ (q ^ ℓ - q ^ (ℓ - 1))`, for all words and for closed words.

The symbol `Θ'` is `IsThetaPrime`: `f = O(g)`, and `f(n) ≥ c g(n)` for some `c > 0` and all large
`n` with `λ ∣ n - ℓ + 1` for some positive integer `λ`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3 (Theorem 3.3 and Corollary 3.4), with the proof of
Theorem 3.3 by Ehrhart theory in Section 4.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ProfileVectorsDeBruijnWanted

open Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn

/-- **Ehrhart quasipolynomial counts of the integer point sets** (Kiah, Puleo and
Milenkovic, Theorem 3.3). Let `S` be a nonempty set of `(k + 1)`-grams over an alphabet `α` with
decidable equality, and suppose that the restricted de Bruijn graph `D(S)` is strongly connected.
Let `λ = cycleLcm S` be the least common multiple of the lengths of the cycles of `D(S)`. Then
there is a period `p ≥ 1` dividing `λ` such that, as functions of the word length `n` for
`n > ℓ = k + 1` (so `n - ℓ + 1 = n - k`), both `|𝓔(n;S)|` and `|𝓕(n;S)|` are quasipolynomials
of degree `|S| - |V(S)|` and period `p`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Theorem 3.3, proved in Section 4. -/
public theorem_wanted card_posSolutions_nonnegSolutions_isQuasiPolynomial {α : Type*}
    [DecidableEq α] {k : ℕ} (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty)
    (hS : IsStronglyConnected S) :
    ∃ p : ℕ, 0 < p ∧ p ∣ cycleLcm S ∧
      IsQuasiPolynomial (fun n => ((posSolutions S (n - k)).ncard : ℚ))
        (S.card - (nodes S).card) p (k + 2) ∧
      IsQuasiPolynomial (fun n => ((nonnegSolutions S (n - k)).ncard : ℚ))
        (S.card - (nodes S).card) p (k + 2)

/-- **Order of growth for closed words** (Kiah, Puleo and Milenkovic, Theorem 3.3). Let `S` be
a nonempty set of `(k + 1)`-grams over an alphabet `α` with decidable equality, and suppose that
the restricted de Bruijn graph `D(S)` is strongly connected. Then the number `|p𝓠̄(n;S)|` of
restricted profiles of closed words of length `n` whose `ℓ`-grams lie in `S`, `ℓ = k + 1`, is
`Θ'(n ^ (|S| - |V(S)|))`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Theorem 3.3. -/
public theorem_wanted card_closedProfiles_isThetaPrime {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty) (hS : IsStronglyConnected S) :
    IsThetaPrime (k + 1) (fun n => ((closedProfiles S (n - k)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card))

/-- **Order of growth for all words** (Kiah, Puleo and Milenkovic, Corollary 3.4). Let `S` be a
nonempty set of `(k + 1)`-grams over an alphabet `α` with decidable equality, and suppose that the
restricted de Bruijn graph `D(S)` is strongly connected. Then the number `|p𝓠(n;S)|` of
restricted profiles of words of length `n` whose `ℓ`-grams lie in `S`, `ℓ = k + 1`, is
`Θ'(n ^ (|S| - |V(S)|))`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Corollary 3.4. -/
public theorem_wanted card_profiles_isThetaPrime {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty) (hS : IsStronglyConnected S) :
    IsThetaPrime (k + 1) (fun n => ((profiles S (n - k)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card))

/-- **Order of growth with a prescribed first node** (Kiah, Puleo and Milenkovic,
Corollary 3.4). Let `S` be a set of `(k + 1)`-grams over an alphabet `α` with decidable equality
whose restricted de Bruijn graph `D(S)` is strongly connected, and let `z ∈ V(S)`. Then the number
`|p𝓠(n;S,z → *)|` of restricted profiles of words of length `n` whose `ℓ`-grams lie in `S` and
whose first `k`-gram is `z`, `ℓ = k + 1`, is `Θ'(n ^ (|S| - |V(S)|))`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Corollary 3.4. -/
public theorem_wanted card_profilesFrom_isThetaPrime {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hS : IsStronglyConnected S) (z : Fin k → α)
    (hz : z ∈ nodes S) :
    IsThetaPrime (k + 1) (fun n => ((profilesFrom S (n - k) z).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card))

/-- **Order of growth with a prescribed last node** (Kiah, Puleo and Milenkovic,
Corollary 3.4). Let `S` be a set of `(k + 1)`-grams over an alphabet `α` with decidable equality
whose restricted de Bruijn graph `D(S)` is strongly connected, and let `z' ∈ V(S)`. Then the
number `|p𝓠(n;S,* → z')|` of restricted profiles of words of length `n` whose `ℓ`-grams lie in
`S` and whose last `k`-gram is `z'`, `ℓ = k + 1`, is `Θ'(n ^ (|S| - |V(S)|))`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Corollary 3.4. -/
public theorem_wanted card_profilesTo_isThetaPrime {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hS : IsStronglyConnected S) (z' : Fin k → α)
    (hz' : z' ∈ nodes S) :
    IsThetaPrime (k + 1) (fun n => ((profilesTo S (n - k) z').ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card))

/-- **Order of growth with equal prescribed end nodes** (Kiah, Puleo and Milenkovic,
Corollary 3.4). Let `S` be a set of `(k + 1)`-grams over an alphabet `α` with decidable equality
whose restricted de Bruijn graph `D(S)` is strongly connected, and let `z ∈ V(S)`. Then the number
`|p𝓠(n;S,z → z)|` of restricted profiles of words of length `n` whose `ℓ`-grams lie in `S` and
whose first and last `k`-grams both equal `z`, `ℓ = k + 1`, is `Θ'(n ^ (|S| - |V(S)|))`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Corollary 3.4. -/
public theorem_wanted card_profilesFromTo_self_isThetaPrime {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hS : IsStronglyConnected S) (z : Fin k → α)
    (hz : z ∈ nodes S) :
    IsThetaPrime (k + 1) (fun n => ((profilesFromTo S (n - k) z z).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card))

/-- **Order of growth for unrestricted ℓ-grams** (Kiah, Puleo and Milenkovic, Theorem 3.3 and
Corollary 3.4 for `S = ⟦q⟧ ^ ℓ`). Let `q ≥ 1` and `k` be natural numbers and let `S` be the set of
all `(k + 1)`-grams over `Fin q`. Then the numbers `|p𝓠(n;q,ℓ)|` and `|p𝓠̄(n;q,ℓ)|` of profile
vectors of all words and of closed words of length `n` are both
`Θ'(n ^ (q ^ ℓ - q ^ (ℓ - 1)))` for `ℓ = k + 1`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Theorem 3.3 and Corollary 3.4. -/
public theorem_wanted card_profiles_univ_isThetaPrime (q k : ℕ) (hq : 0 < q) :
    IsThetaPrime (k + 1)
        (fun n => ((profiles (Finset.univ : Finset (Fin (k + 1) → Fin q)) (n - k)).ncard : ℝ))
        (fun n => (n : ℝ) ^ (q ^ (k + 1) - q ^ k)) ∧
      IsThetaPrime (k + 1)
        (fun n =>
          ((closedProfiles (Finset.univ : Finset (Fin (k + 1) → Fin q)) (n - k)).ncard : ℝ))
        (fun n => (n : ℝ) ^ (q ^ (k + 1) - q ^ k))

end WantedExt.Biology.ComputationalBiology.ProfileVectorsDeBruijnWanted
