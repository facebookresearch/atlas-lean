/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.CopMEM
public meta import CSLibExt.Bioinformatics.Alignment.CopMEM

/-!
# copMEM coprime sampling tests

Fixtures for `sampledPositions`, `IsSeedHit` and `extendSeed`, checked against the maximal exact
matches of small strings found by a brute-force scan of all triples. With the steps `k₁ = 2` and
`k₂ = 3`, the seed length `K = 2` and `L = 7`, so that `k₁ k₂ = L - K + 1`, a MEM of length seven
contains a seed hit whose extension is the MEM. With `L = 6`, so that `k₁ k₂ > L - K + 1`, and with
the steps `2` and `2`, which are not coprime, a MEM of length at least `L` contains no seed hit.
The number of sampled positions is `⌈(n - K + 1) / k⌉` on small cases; it reaches `⌈n / k⌉`, and
exceeds it for `K = 0`. On pseudo-random strings, every MEM of length at least `L` is the extension
of a seed hit, for coprime steps with `k₁ k₂ ≤ L - K + 1` and for the single-genome steps
`L - K + 1` and `1`, and every seed hit extends to a MEM. Each `#guard` throws on a disagreement.
-/

namespace Cslib.Bioinformatics.Alignment.CopMEM

open Cslib.Bioinformatics.Alignment.MaximalMatches

/-- The maximal exact matches of length at least `L` of `R` and `Q`, found by testing every triple
`(a, b, ℓ)` with `a < |R|`, `b < |Q|` and `ℓ ≤ min |R| |Q|`. -/
def bruteMEMs {α : Type} [DecidableEq α] (R Q : List α) (L : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range R.length).flatMap fun a => (List.range Q.length).flatMap fun b =>
    (List.range (min R.length Q.length + 1)).map fun ℓ => (a, b, ℓ)).filter
      fun m => decide (IsMaximalMatch [] R Q L m.1 m.2.1 m.2.2)

/-- The seed hits of `R` and `Q` with the steps `k₁` and `k₂` and the seed length `K`, found by
testing every pair of positions. -/
def seedHits {α : Type} [DecidableEq α] (R Q : List α) (k₁ k₂ K : ℕ) : List (ℕ × ℕ) :=
  ((List.range (R.length + 1)).flatMap fun p => (List.range (Q.length + 1)).map fun q =>
    (p, q)).filter fun h => decide (IsSeedHit R Q k₁ k₂ K h.1 h.2)

/-! ### The number-theoretic core -/

-- With `k₁ = 2` and `k₂ = 3`, the elements `r₁`, `r₁ + 2`, `r₁ + 4` meet every residue modulo 3.
example : ∀ r₁ < 2, ∀ r < 3, ∃ i < 3, ∃ j < 3, i * 2 + r₁ = j * 3 + r := by decide

-- With `k₁ = 2` and `k₂ = 4`, which are not coprime, the elements `0, 2, 4, 6` are all even, so
-- none has the form `4 j + 1`.
example : ¬ ∃ i < 4, ∃ j, i * 2 + 0 = j * 4 + 1 := by omega

-- For `1 ≤ k₁, k₂ ≤ 7`, the residues modulo `k₂` of `i k₁ + r₁`, `i < k₂`, cover all residues for
-- every `r₁ < k₁` exactly when `k₁` and `k₂` are coprime.
#guard (List.range 8).all fun k₁ => (List.range 8).all fun k₂ =>
  k₁ == 0 || k₂ == 0 ||
    ((List.range k₁).all fun r₁ => (List.range k₂).all fun r =>
      (List.range k₂).any fun i => (i * k₁ + r₁) % k₂ == r) == (Nat.gcd k₁ k₂ == 1)

/-! ### A long MEM and its seed hit -/

/-- A reference whose window `R₁[1, 8)` is `1 2 3 4 5 6 7`. -/
def R₁ : List ℕ := [9, 1, 2, 3, 4, 5, 6, 7, 8]
/-- A query whose window `Q₁[2, 9)` is `1 2 3 4 5 6 7`. -/
def Q₁ : List ℕ := [0, 0, 1, 2, 3, 4, 5, 6, 7, 0]

-- `(1, 2, 7)` is the one MEM of length at least seven, and for `k₁ = 2`, `k₂ = 3`, `K = 2` and
-- `L = 7` its seed hit is at the offset `t = 1`: positions `2` of `R₁` and `3` of `Q₁`.
example : IsMaximalMatch [] R₁ Q₁ 7 1 2 7 := by decide
example : IsSeedHit R₁ Q₁ 2 3 2 2 3 := by decide
example : extendSeed R₁ Q₁ 2 2 3 = (1, 2, 7) := by decide
#guard bruteMEMs R₁ Q₁ 7 = [(1, 2, 7)]
#guard seedHits R₁ Q₁ 2 3 2 = [(2, 3)]

-- The theorem finds it.
example : ∃ t, t + 2 ≤ 7 ∧ IsSeedHit R₁ Q₁ 2 3 2 (1 + t) (2 + t) ∧
    extendSeed R₁ Q₁ 2 (1 + t) (2 + t) = (1, 2, 7) :=
  ((copMEM_sampling_finds_long_mems (α := ℕ)).2.1 R₁ Q₁ 2 3 2 7 (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by norm_num)).1 1 2 7 (by decide)

/-! ### Both hypotheses of the corollary are needed -/

/-- A reference whose window `R₂[1, 7)` is `1 2 3 4 5 6`. -/
def R₂ : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]
/-- A query whose window `Q₂[1, 7)` is `1 2 3 4 5 6`. -/
def Q₂ : List ℕ := [9, 1, 2, 3, 4, 5, 6, 8]

-- With `k₁ = 2`, `k₂ = 3`, `K = 2` and `L = 6`, so that `k₁ k₂ = 6 > L - K + 1 = 5`, the MEM
-- `(1, 1, 6)` has length at least `L`, but no pair of sampled positions is a seed hit.
example : ¬ 2 * 3 ≤ 6 - 2 + 1 := by decide
example : IsMaximalMatch [] R₂ Q₂ 6 1 1 6 := by decide
example : ∀ p < 9, ∀ q < 9, ¬ IsSeedHit R₂ Q₂ 2 3 2 p q := by decide
#guard seedHits R₂ Q₂ 2 3 2 = []

/-- A reference that starts with `1 2 3 4`. -/
def R₃ : List ℕ := [1, 2, 3, 4, 7]
/-- A query whose window `Q₃[1, 5)` is `1 2 3 4`. -/
def Q₃ : List ℕ := [9, 1, 2, 3, 4, 8]

-- With `k₁ = k₂ = 2`, `K = 1` and `L = 4`, so that `k₁ k₂ = L - K + 1` but `gcd(k₁, k₂) = 2`,
-- the MEM `(0, 1, 4)` has length at least `L`, but no pair of sampled positions is a seed hit.
example : ¬ Nat.Coprime 2 2 := by norm_num
example : 2 * 2 ≤ 4 - 1 + 1 := by decide
example : IsMaximalMatch [] R₃ Q₃ 4 0 1 4 := by decide
example : ∀ p < 6, ∀ q < 7, ¬ IsSeedHit R₃ Q₃ 2 2 1 p q := by decide
#guard seedHits R₃ Q₃ 2 2 1 = []

/-! ### The number of sampled positions -/

-- From a string of length five, step two samples the positions `0, 2, 4`: `⌈5 / 2⌉ = 3` of them.
#guard sampledPositions 5 2 1 = {0, 2, 4}
example : (sampledPositions 5 2 1).card = 3 := by decide
example : ⌈(5 : ℚ) / 2⌉₊ = 3 := by norm_num [Nat.ceil_eq_iff]
-- Seeds of length three end inside the string: only `0` and `2`.
#guard sampledPositions 5 2 3 = {0, 2}
-- With `K = 0` the empty seed at the end is sampled too: three positions against `⌈4 / 2⌉ = 2`.
#guard sampledPositions 4 2 0 = {0, 2, 4}
example : ⌈(4 : ℚ) / 2⌉₊ = 2 := by norm_num [Nat.ceil_eq_iff]
-- For `n < 12`, `0 < k < 6` and `K < 6`, exactly `⌈(n - K + 1) / k⌉` positions are sampled, and for
-- `K ≥ 1` at most `⌈n / k⌉`, with each ceiling `⌈m / k⌉` written as `(m + k - 1) / k`.
#guard (List.range 12).all fun n => (List.range 6).all fun k => (List.range 6).all fun K =>
  k == 0 || ((sampledPositions n k K).card == (n + 1 - K + k - 1) / k &&
    (K == 0 || decide ((sampledPositions n k K).card ≤ (n + k - 1) / k)))

/-! ### Pseudo-random strings -/

/-- A pseudo-random string of length `n` over `{0, 1}`, read off a linear congruential generator. -/
def randString (seed n : ℕ) : List ℕ :=
  (List.range n).map fun i => (fun x => (x * 75 + 74) % 65537)^[i + 1] (seed + 1) / 256 % 2

/-- The pairs `(R, Q)` of the randomized checks: `Q` repeats two windows of `R`, so that the pair
has long MEMs. -/
def randPairs : List (List ℕ × List ℕ) :=
  (List.range 8).map fun seed =>
    let R := randString seed 16
    (R, R.drop (seed % 3 + 1) ++ [2] ++ (R.drop (seed % 4)).take 9)

/-- Steps `(k₁, k₂)`, seed lengths `K` and lengths `L` with `gcd(k₁, k₂) = 1` and
`k₁ k₂ ≤ L - K + 1`, among them the single-genome steps `(L - K + 1, 1)`. -/
def params : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 1, 1), (2, 1, 2, 3), (1, 2, 2, 3), (2, 3, 1, 6), (3, 2, 2, 7), (2, 3, 2, 7),
    (2, 3, 3, 9), (3, 4, 1, 12), (4, 1, 3, 6), (6, 1, 2, 7)]

#guard params.all fun (k₁, k₂, K, L) => Nat.gcd k₁ k₂ == 1 && K ≤ L && k₁ * k₂ ≤ L - K + 1

-- Every MEM of length at least `L` is the extension of a seed hit inside it, at the same offset in
-- both strings.
#guard randPairs.all fun (R, Q) => params.all fun (k₁, k₂, K, L) =>
  (bruteMEMs R Q L).all fun (a, b, ℓ) => (seedHits R Q k₁ k₂ K).any fun (p, q) =>
    a ≤ p && b ≤ q && p - a == q - b && p - a + K ≤ ℓ && extendSeed R Q K p q == (a, b, ℓ)

-- The checks are not vacuous: each pair has a MEM of length at least twelve.
#guard randPairs.all fun (R, Q) => !(bruteMEMs R Q 12).isEmpty

-- Every seed hit, with `K ≥ 1`, extends to a MEM.
#guard randPairs.all fun (R, Q) => params.all fun (k₁, k₂, K, _) =>
  (seedHits R Q k₁ k₂ K).all fun (p, q) =>
    let m := extendSeed R Q K p q
    decide (IsMaximalMatch [] R Q 1 m.1 m.2.1 m.2.2)

end Cslib.Bioinformatics.Alignment.CopMEM
