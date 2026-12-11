/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.ArrayDNASynthesis
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.UniformOn

/-!
# Asymptotic cost of batched synthesis of random DNA strands

In array-based DNA synthesis a pool of `M` strands of `n` bases is printed in `k` batches of
`M / k` strands. A batch grows along one reference strand, of which each of its strands must be a
subsequence, so a batch costs the length of a shortest common supersequence of its strands
(`shortestCommonSupersequenceLength`) and a partition of the pool into batches costs the sum of
the costs of its batches (`totalCost`). The cost of the pool (`poolCost`) is the least cost of a
partition into `k` batches of `M / k` strands (`IsEqualPartition`). The strands of the pool are
drawn independently and uniformly, either from all strands of `n` bases or from the strands
without homopolymers (`strandsWithoutHomopolymers`); every set of bases is an event
(`instMeasurableSpaceBase`), and the law of the pool is the product of the uniform probabilities.

`batched_synthesis_cost_random_strands` states the source's upper bounds (Theorem 1.2), its lower
bounds (Theorem 1.3) and the consequence it draws from them.

* The source's upper bounds are for a partition that can be computed efficiently. Its proof
  (Section 5) sorts the strands by their cost under the periodic reference `(ACGT)*`
  (`synthesisCost acgt`) and cuts the sorted list into `k` consecutive blocks of `M / k` strands.
  The statement bounds the cost of every such partition (`IsCostSorted`), whatever the order among
  strands of equal cost; it says nothing about the time needed to compute one.
* The source states the upper bound for strands without homopolymers for every `n`; the statement
  asks for `n ≥ n₀`, which the source's proof needs: its bound `Q_{1/2-δ} ≤ 2n - α√n` (Section
  5.1) on a quantile of the cost under `(ACGT)*` comes from a normal approximation and fails for
  `n = 1`, where that quantile is `2` for `δ = 1/12`. For `n = 1` the upper bound itself fails:
  a strand of one base has no homopolymers and a batch of such strands costs its number of
  distinct bases. With `k = 3` and `M ≥ 1002` divisible by `3`, a batch of `M / 3` strands
  contains two distinct bases unless one base occurs at least `M / 3` times in the pool, which by
  Hoeffding's inequality has probability at most `4 exp (-M / 72)`. Otherwise every partition costs
  at least `6 > 6 - 3 C₁`, so the bound holds with probability less than `1 - 1 / M`.
* The source states the consequence with probability `1 - o(1)`; the statement gives
  probability `1 - C / M`.

Source: K. Makarychev, M. Z. Rácz, C. Rashtchian and S. Yekhanin, "Batch Optimization for DNA
Synthesis", IEEE Transactions on Information Theory 68 (2022), 7454–7470,
doi:10.1109/TIT.2022.3184903; numbering as in arXiv:2011.14532v2: Section 1.1, Theorems 1.2 and
1.3 and the paragraph after them, and Section 5.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.BatchedDNASynthesisWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.ComputationalBiology.ArrayDNASynthesis
open scoped List

-- Every set of bases is an event, so that the uniform probability on a finite set of strands
-- gives each event the proportion of the set's strands that it contains.
instance instMeasurableSpaceBase : MeasurableSpace Base := ⊤

/-- **Shortest common supersequence length.** The length of a shortest common supersequence of a
set $B$ of words over an alphabet $\alpha$: the least length of a word $R$ over $\alpha$ such that
every word of $B$ is a subsequence of $R$ (obtained from $R$ by deleting letters). It is $0$ when
$B$ is empty or consists of the empty word, and also, by Lean's convention for an empty set of
lengths, when no word has every word of $B$ as a subsequence, which happens exactly when $B$ is
infinite. -/
noncomputable def shortestCommonSupersequenceLength {α : Type*} (B : Set (List α)) : ℕ :=
  sInf {m | ∃ R : List α, R.length = m ∧ ∀ S ∈ B, S <+ R}

/-- **Strands without homopolymers.** The strands of $n$ bases without homopolymers: the maps
$S$ from $\{0, \dots, n - 1\}$ to the bases $A, C, G, T$ with $S_i \ne S_{i+1}$ for every
$i < n - 1$. -/
def strandsWithoutHomopolymers (n : ℕ) : Set (Fin n → Base) :=
  {S | ∀ i j : Fin n, (j : ℕ) = i + 1 → S i ≠ S j}

/-- **Partition into equal batches.** A map $\pi$ from the positions $\{0, \dots, M - 1\}$ of a
pool of $M$ strands to $k$ batches $\{0, \dots, k - 1\}$ is a partition into $k$ equal batches
when each batch receives exactly $M / k$ positions (natural-number division, so that such a map
exists exactly when $k$ divides $M$). -/
def IsEqualPartition {M k : ℕ} (π : Fin M → Fin k) : Prop :=
  ∀ i : Fin k, (Finset.univ.filter fun j => π j = i).card = M / k

/-- **Total cost of a batched synthesis.** For a pool of $M$ strands of $n$ bases, a map
$j \mapsto S_j$ from the positions $\{0, \dots, M - 1\}$ to the strands, and a map $\pi$ from the
positions to $k$ batches, the sum over the batches $i$ of the length of a shortest common
supersequence of the strands $S_j$, read as words of $n$ bases, at the positions $j$ with
$\pi(j) = i$. -/
noncomputable def totalCost {n M k : ℕ} (pool : Fin M → Fin n → Base) (π : Fin M → Fin k) : ℕ :=
  ∑ i : Fin k, shortestCommonSupersequenceLength {S | ∃ j, π j = i ∧ List.ofFn (pool j) = S}

/-- **Cost of a pool of strands.** For a pool of $M$ strands of $n$ bases, a map from the
positions $\{0, \dots, M - 1\}$ to the strands, the least total cost (`totalCost`) of a partition
of the positions into $k$ equal batches (`IsEqualPartition`). It is $0$ when there is no such
partition. -/
noncomputable def poolCost {n M : ℕ} (k : ℕ) (pool : Fin M → Fin n → Base) : ℕ :=
  sInf {c | ∃ π : Fin M → Fin k, IsEqualPartition π ∧ totalCost pool π = c}

/-- **Batches sorted by cost.** For a pool of $M$ strands of $n$ bases, a map $j \mapsto S_j$
from the positions $\{0, \dots, M - 1\}$ to the strands, a map $\pi$ from the positions to $k$
batches sorts the strands by cost when $\operatorname{cost}(S_j) \le \operatorname{cost}(S_{j'})$
whenever $\pi(j) < \pi(j')$. Here $\operatorname{cost}(S)$ is the cost of the strand $S$, read as
a word of $n$ bases, under the periodic reference $(ACGT)^*$ (`synthesisCost acgt`): the length of
the shortest prefix of $ACGTACGT\cdots$ of which $S$ is a subsequence. A partition into $k$ equal
batches that sorts the strands by cost puts the $M / k$ cheapest strands in batch $0$, the next
$M / k$ in batch $1$, and so on, with any order among strands of equal cost. -/
def IsCostSorted {n M k : ℕ} (pool : Fin M → Fin n → Base) (π : Fin M → Fin k) : Prop :=
  ∀ j j' : Fin M, π j < π j' →
    synthesisCost acgt (List.ofFn (pool j)) ≤ synthesisCost acgt (List.ofFn (pool j'))

/-- **Asymptotic cost of batched synthesis of random DNA strands.** Fix a strand length $n$ and a
strand universe $\mathcal U$: either all maps $S$ from $\{0, \dots, n - 1\}$ to the bases
$A, C, G, T$ (unconstrained strands), or the strands without homopolymers, those with
$S_i \ne S_{i+1}$ for every $i < n - 1$ (`strandsWithoutHomopolymers`). A pool $\mathcal S$ of
$M$ strands is a map from the positions $\{0, \dots, M - 1\}$ to the strands, drawn with $M$
independent uniform strands of $\mathcal U$: its law is the product (`Measure.pi`) of $M$ copies
of the uniform probability on $\mathcal U$ (`uniformOn`), every set of strands being an event, and
"with probability at least $p$" means that the event has probability at least $p$ under this law.
A partition into $k$ equal batches sends the positions to $k$ batches, $M / k$ positions to each
(`IsEqualPartition`). Its total cost (`totalCost`) is the sum over the batches of the length of a
shortest common supersequence of the batch's strands, read as words of $n$ bases. The cost
$\operatorname{cost}(\mathcal S)$ of the pool (`poolCost`) is the least total cost of a partition
into $k$ equal batches. A partition is sorted by cost (`IsCostSorted`) when every strand of an
earlier batch costs at most every strand of a later batch under the periodic reference
$(ACGT)^*$, the cost of a strand being the length of the shortest prefix of $ACGTACGT\cdots$ of
which it is a subsequence. Logarithms are natural, with Lean's conventions $\log 0 = 0$,
$x / 0 = 0$ and $\sqrt x = 0$ for $x < 0$; under them each bound on $k$ below fails for every
$M \le 2$, $\log \log M > 0$ for $M \ge 3$, and the condition $M \ge 10 n^2 \log n$ holds for
every $M$ when $n \le 1$.

There are real constants $C_1 > 0$, $C_2$, $c_1$, $c_2 > 0$ and $C$ and a natural number $n_0$
such that, for all natural numbers $n$, $M$ and $k$ with $k \mid M$:

1. (Upper bound, strands without homopolymers.) If $n \ge n_0$ and
   $3 \le k \le \frac14 \sqrt{M / \log M}$, then with probability at least $1 - 1/M$ every
   partition into $k$ equal batches that is sorted by cost has total cost at most
   $2nk - C_1 k \sqrt n$.
2. (Upper bound, unconstrained strands.) If $3 \le k \le \frac14 \sqrt{M / \log M}$, then with
   probability at least $1 - 1/M$ every partition into $k$ equal batches that is sorted by cost
   has total cost at most $\frac52 nk + C_2 \sqrt{n \log M}$.
3. (Lower bound, strands without homopolymers.) If $M \ge 10 n^2 \log n$ and
   $1 \le k \le \frac1{10} \sqrt{\log M / \log \log M}$, then with probability at least
   $1 - c_1/M$ every partition into $k$ equal batches has total cost at least
   $2nk - c_1 k \sqrt{n \log k}$.
4. (Lower bound, unconstrained strands.) If $M \ge 10 n^2 \log n$, $M \le e^n$ and
   $1 \le k \le \frac1{10} \sqrt{\log M / \log \log M}$, then with probability at least
   $1 - c_2^{-1}/M$ every partition into $k$ equal batches has total cost at least
   $\frac52 nk + c_2 \sqrt{n \log M}$.
5. (Consequence, strands without homopolymers.) If $n \ge n_0$, $M \ge 10 n^2 \log n$ and
   $3 \le k \le \frac1{10} \sqrt{\log M / \log \log M}$, then with probability at least
   $1 - C/M$ both $\operatorname{cost}(\mathcal S) \ge 2nk - c_1 k \sqrt{n \log k}$ and
   $\operatorname{cost}(\mathcal S) \le 2nk - C_1 k \sqrt n$.
6. (Consequence, unconstrained strands.) If $M \ge 10 n^2 \log n$, $M \le e^n$ and
   $3 \le k \le \frac1{10} \sqrt{\log M / \log \log M}$, then with probability at least
   $1 - C/M$ both $\operatorname{cost}(\mathcal S) \ge \frac52 nk + c_2 \sqrt{n \log M}$ and
   $\operatorname{cost}(\mathcal S) \le \frac52 nk + C_2 \sqrt{n \log M}$.

Source: K. Makarychev, M. Z. Rácz, C. Rashtchian and S. Yekhanin, "Batch Optimization for DNA
Synthesis", IEEE Transactions on Information Theory 68 (2022), 7454–7470; numbering as in
arXiv:2011.14532v2: Theorem 1.2 (parts 1 and 2), Theorem 1.3 (parts 3 and 4) and the paragraph
after Theorem 1.3 (parts 5 and 6). The source states its upper bounds for a partition computed
efficiently, which its proof (Section 5) takes sorted by cost, and states part 1 for every $n$;
it states the consequence with probability $1 - o(1)$. -/
public theorem_wanted batched_synthesis_cost_random_strands :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ c₁ c₂ C : ℝ, 0 < c₂ ∧ ∃ n₀ : ℕ,
      (∀ n M k : ℕ, n₀ ≤ n → 3 ≤ k → (k : ℝ) ≤ Real.sqrt (M / Real.log M) / 4 → k ∣ M →
        1 - 1 / (M : ℝ) ≤
          (Measure.pi fun _ : Fin M => uniformOn (strandsWithoutHomopolymers n)).real
            {pool | ∀ π : Fin M → Fin k, IsEqualPartition π → IsCostSorted pool π →
              (totalCost pool π : ℝ) ≤ 2 * n * k - C₁ * k * Real.sqrt n}) ∧
      (∀ n M k : ℕ, 3 ≤ k → (k : ℝ) ≤ Real.sqrt (M / Real.log M) / 4 → k ∣ M →
        1 - 1 / (M : ℝ) ≤
          (Measure.pi fun _ : Fin M => uniformOn (Set.univ : Set (Fin n → Base))).real
            {pool | ∀ π : Fin M → Fin k, IsEqualPartition π → IsCostSorted pool π →
              (totalCost pool π : ℝ) ≤ 5 / 2 * n * k + C₂ * Real.sqrt (n * Real.log M)}) ∧
      (∀ n M k : ℕ, 10 * (n : ℝ) ^ 2 * Real.log n ≤ M → 1 ≤ k →
        (k : ℝ) ≤ Real.sqrt (Real.log M / Real.log (Real.log M)) / 10 → k ∣ M →
        1 - c₁ / M ≤
          (Measure.pi fun _ : Fin M => uniformOn (strandsWithoutHomopolymers n)).real
            {pool | ∀ π : Fin M → Fin k, IsEqualPartition π →
              2 * n * k - c₁ * k * Real.sqrt (n * Real.log k) ≤ (totalCost pool π : ℝ)}) ∧
      (∀ n M k : ℕ, 10 * (n : ℝ) ^ 2 * Real.log n ≤ M → (M : ℝ) ≤ Real.exp n → 1 ≤ k →
        (k : ℝ) ≤ Real.sqrt (Real.log M / Real.log (Real.log M)) / 10 → k ∣ M →
        1 - c₂⁻¹ / M ≤
          (Measure.pi fun _ : Fin M => uniformOn (Set.univ : Set (Fin n → Base))).real
            {pool | ∀ π : Fin M → Fin k, IsEqualPartition π →
              5 / 2 * n * k + c₂ * Real.sqrt (n * Real.log M) ≤ (totalCost pool π : ℝ)}) ∧
      (∀ n M k : ℕ, n₀ ≤ n → 10 * (n : ℝ) ^ 2 * Real.log n ≤ M → 3 ≤ k →
        (k : ℝ) ≤ Real.sqrt (Real.log M / Real.log (Real.log M)) / 10 → k ∣ M →
        1 - C / M ≤
          (Measure.pi fun _ : Fin M => uniformOn (strandsWithoutHomopolymers n)).real
            {pool | 2 * n * k - c₁ * k * Real.sqrt (n * Real.log k) ≤ (poolCost k pool : ℝ) ∧
              (poolCost k pool : ℝ) ≤ 2 * n * k - C₁ * k * Real.sqrt n}) ∧
      (∀ n M k : ℕ, 10 * (n : ℝ) ^ 2 * Real.log n ≤ M → (M : ℝ) ≤ Real.exp n → 3 ≤ k →
        (k : ℝ) ≤ Real.sqrt (Real.log M / Real.log (Real.log M)) / 10 → k ∣ M →
        1 - C / M ≤
          (Measure.pi fun _ : Fin M => uniformOn (Set.univ : Set (Fin n → Base))).real
            {pool | 5 / 2 * n * k + c₂ * Real.sqrt (n * Real.log M) ≤ (poolCost k pool : ℝ) ∧
              (poolCost k pool : ℝ) ≤ 5 / 2 * n * k + C₂ * Real.sqrt (n * Real.log M)})

end WantedExt.Biology.ComputationalBiology.BatchedDNASynthesisWanted
