/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.PoissonBinomial

@[expose] public section

namespace WantedExt.Biology.TruncatedPoissonBinomialTailWanted

open ProbabilityTheory
open scoped BigOperators

structure TruncatedState (K : ℕ) where
  mass : Fin K → ℝ
  tail : ℝ
  operations : ℕ

noncomputable def truncatedStep (K : ℕ) (hK : 1 ≤ K) (a : ℝ)
    (s : TruncatedState K) : TruncatedState K :=
  let b := 1 - a
  { mass := fun j =>
      if j.val = 0 then b * s.mass j
      else a * s.mass ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ +
        b * s.mass j
    tail := s.tail + a * s.mass
      ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hK) Nat.zero_lt_one⟩
    operations := s.operations + 1 +
      (∑ j : Fin K, if j.val = 0 then 1 else 3) + 2 }

noncomputable def truncatedRun (K : ℕ) (hK : 1 ≤ K) :
    {N : ℕ} → (Fin N → ℝ) → TruncatedState K
  | 0, _ => { mass := fun j => if j.val = 0 then 1 else 0, tail := 0, operations := 0 }
  | n + 1, p => truncatedStep K hK (p (Fin.last n)) (truncatedRun K hK (Fin.init p))

def trialPrefix {N : ℕ} (p : Fin N → ℝ) (n : ℕ) (hn : n ≤ N) : Fin n → ℝ :=
  fun i => p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩

/-- **Truncated Poisson-binomial tail recursion.** For `N` error probabilities in `[0, 1]`
and an observed count `K ≥ 1`, the upper tail of each chronological prefix starts at zero
and increases by the next probability times the previous mass at `K - 1`. The state
`truncatedRun K hK` starts with unit mass at zero and zero elsewhere, retains precisely
the masses indexed by `Fin K`, updates them simultaneously by the first-step recurrence,
and accumulates the tail using the previous state. Its masses and tail equal the canonical
Poisson-binomial masses and upper tail at every prefix.

Each stage materializes every retained mass once and stores it for subsequent table lookups.
Arithmetic additions, subtractions and multiplications on reals each cost one; assignments,
indexing, comparisons and initialization are not counted. Computing `1 - a` once costs one,
the zero-mass update costs one, each other retained-mass update costs three, and the tail
update costs two. Thus the recorded cost is `(3 * K + 1) * N ≤ 4 * K * N`. For comparison,
the same algorithm retaining all `N + 1` masses, including zeros above the current support,
computes the full mass function in `(3 * (N + 1) + 1) * N ≤ 7 * N ^ 2` operations.
These exact bounds express `O(KN)` and `O(N²)` arithmetic cost, respectively.

Every tail increment is nonnegative, the partial tails are nondecreasing, and exceeding
any real threshold at a prefix implies that the final tail exceeds that threshold.

Source: A. Wilm et al., "LoFreq: a sequence-quality aware, ultra-sensitive variant caller
for uncovering cell-population heterogeneity from high-throughput sequencing datasets",
Nucleic Acids Research 40 (2012), 11189–11201, Materials and Methods,
"Runtime optimization", Equation (2), https://doi.org/10.1093/nar/gks918. -/
public theorem_wanted truncated_poisson_binomial_tail_recursion
    (N : ℕ) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (K : ℕ) (hK : 1 ≤ K) :
    let S := fun (n : ℕ) (hn : n ≤ N) => poissonBinomialTail (trialPrefix p n hn) K
    S 0 (Nat.zero_le N) = 0 ∧
    (∀ (n : ℕ) (hn : n + 1 ≤ N),
      S (n + 1) hn = S n (Nat.le_trans (Nat.le_succ n) hn) +
        p ⟨n, hn⟩ *
          poissonBinomialPMF (trialPrefix p n (Nat.le_trans (Nat.le_succ n) hn)) (K - 1)) ∧
    (∀ (n : ℕ) (hn : n ≤ N),
      let r := truncatedRun K hK (trialPrefix p n hn)
      (∀ j : Fin K, r.mass j = poissonBinomialPMF (trialPrefix p n hn) j.val) ∧
      r.tail = S n hn ∧
      r.operations = (3 * K + 1) * n ∧ r.operations ≤ 4 * K * n) ∧
    (let full := truncatedRun (N + 1) (Nat.succ_le_succ (Nat.zero_le N)) p
     (∀ j : Fin (N + 1), full.mass j = poissonBinomialPMF p j.val) ∧
     full.operations = (3 * (N + 1) + 1) * N ∧ full.operations ≤ 7 * N ^ 2) ∧
    (∀ (n : ℕ) (hn : n + 1 ≤ N),
      0 ≤ p ⟨n, hn⟩ *
        poissonBinomialPMF (trialPrefix p n (Nat.le_trans (Nat.le_succ n) hn)) (K - 1)) ∧
    (∀ (m n : ℕ) (hm : m ≤ N) (hn : n ≤ N), m ≤ n → S m hm ≤ S n hn) ∧
    (∀ (t : ℝ) (n : ℕ) (hn : n ≤ N), S n hn > t → S N (Nat.le_refl N) > t)

end WantedExt.Biology.TruncatedPoissonBinomialTailWanted
