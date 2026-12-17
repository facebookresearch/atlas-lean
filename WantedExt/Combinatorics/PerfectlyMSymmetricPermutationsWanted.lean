/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.PerfectlyMSymmetricPermutationsWanted

/-!
# Perfectly m-symmetric permutations

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-030-0034`), CC BY 4.0.

Clause inventory from [AMR-030-0034] (Cooper - Combinatorial Problems I Like (2020 snapshot), Permutations, source-order bullet 34, https://people.math.sc.edu/cooper/combprob.html):

- (C1) `m : ℕ` with `1 ≤ m`.
- (C2) `n : ℕ` with `m ≤ n`.
- (C3) `permN : Equiv.Perm (Fin n)` for permutations on `n` symbols.
- (C4) `permM : Equiv.Perm (Fin m)` for permutations on `m` symbols.
- (C5) Occurrence via `e : Fin m → Fin n` with `StrictMono e` and
  `∀ i j, (permM i < permM j ↔ permN (e i) < permN (e j))`.
- (C6) Count via `Nat.card` of such `e`.
- (C7) Exact value `Nat.factorial n / (Nat.factorial m ^ 2 * Nat.factorial (n - m))`.
- (C8) Perfectly `m`-symmetric: `1 ≤ m ∧ m ≤ n ∧ ∀ permM, count = exact value`.
- (C9) Open threshold `3 < m` (Yes for `m = 1, 2, 3` is context only).
- (C10) Existence: `∃ n, ∃ permN, perfectly m-symmetric`.
- (C11) Infinitude: `Set.Infinite` of pairs in `Sigma (fun n : ℕ => Equiv.Perm (Fin n))`
  satisfying perfectly `m`-symmetric.
- (C12) Combined question: `∀ m : ℕ, 3 < m → (existence ∧ infinitude)`.

The classical pattern reading is forced by the source formula `n!/(m!^2*(n-m)!)`, which equals
`C(n,m)/m!`.
-/

/-- Pattern occurrence from [AMR-030-0034] (Cooper - Combinatorial Problems I Like (2020 snapshot), Permutations, source-order bullet 34, https://people.math.sc.edu/cooper/combprob.html): `e` is strictly monotone and preserves relative order between `permM` and `permN`. -/
def IsPatternOccurrence (m n : ℕ) (permN : Equiv.Perm (Fin n)) (permM : Equiv.Perm (Fin m))
    (e : Fin m → Fin n) : Prop :=
  StrictMono e ∧ ∀ i j : Fin m, (permM i < permM j ↔ permN (e i) < permN (e j))

/-- Pattern count from [AMR-030-0034] (Cooper - Combinatorial Problems I Like (2020 snapshot), Permutations, source-order bullet 34, https://people.math.sc.edu/cooper/combprob.html): number of strictly monotone embeddings giving pattern `permM` inside `permN`. -/
noncomputable def patternCount (m n : ℕ) (permN : Equiv.Perm (Fin n))
    (permM : Equiv.Perm (Fin m)) : ℕ :=
  Nat.card { e : Fin m → Fin n // IsPatternOccurrence m n permN permM e }

/-- Perfectly m-symmetric permutation from [AMR-030-0034] (Cooper - Combinatorial Problems I Like (2020 snapshot), Permutations, source-order bullet 34, https://people.math.sc.edu/cooper/combprob.html): `1 ≤ m`, `m ≤ n`, and every `permM` has count equal to `n!/(m!^2*(n-m)!)`. -/
noncomputable def IsPerfectlyMSymmetric (m n : ℕ) (permN : Equiv.Perm (Fin n)) : Prop :=
  1 ≤ m ∧ m ≤ n ∧ ∀ permM : Equiv.Perm (Fin m),
    patternCount m n permN permM =
      Nat.factorial n / (Nat.factorial m ^ 2 * Nat.factorial (n - m))

/-- Open infinitude and existence question from [AMR-030-0034] (Cooper - Combinatorial Problems I Like (2020 snapshot), Permutations, source-order bullet 34, https://people.math.sc.edu/cooper/combprob.html): for every `m` with `3 < m`, there exists a perfectly m-symmetric permutation and infinitely many such pairs exist. -/
noncomputable def conjecture : Prop :=
  ∀ m : ℕ, 3 < m →
    ((∃ n : ℕ, ∃ permN : Equiv.Perm (Fin n), IsPerfectlyMSymmetric m n permN) ∧
      Set.Infinite
        { p : Sigma (fun n : ℕ => Equiv.Perm (Fin n)) | IsPerfectlyMSymmetric m p.1 p.2 })

-- Carried source audit `AMR-030-0034` (see the Moved/ record).

/--
Resolved false: Refuted. Beniamini-Lavee-Linial Theorem 2: no k-balanced permutations exist for
k>=4 (every k-pattern occurring C(n,k)/k! times). In the Lean definition (m<=n, every m-pattern
count equals Nat floor of n!/(m!^2 (n-m)!)), counts over all m-patterns sum to C(n,m), so
equality with the floor forces divisibility. The definition is then exactly m-balanced (n=m is
excluded automatically). So for m=4 there is no witness and the universal
existence-and-infinitude claim is false. This records external mathematics; no external Lean
proof was replayed or imported by this migration. Source: G. Beniamini, N. Lavee, N. Linial, How
balanced can permutations be?, Combinatorica (2024), https://arxiv.org/abs/2306.16954. Moved
from `OpenConjectures/Combinatorics/PerfectlyMSymmetricPermutations`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Combinatorics.PerfectlyMSymmetricPermutationsWanted
