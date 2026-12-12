/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The cherry distribution of unrooted phylogenetic trees

Choi, Thompson and Wu compute the distribution of the number `Bₙ` of cherries
— pairs of leaves adjacent to a common vertex — of a random unrooted binary
phylogenetic tree with `n` leaves, under the PDA model, where the tree is
uniform over all `(2n-5)!!` such trees, and under the YHK model, where the
tree grows by attaching each new leaf to a uniformly chosen pendant edge.
They give a recursion in `n` for each model, a closed form and the first two
moments under PDA, the first two moments under YHK, the mean number `Aₙ` of
pitchforks, and the log-concavity and the mode of both cherry distributions.

Trees are modelled here as graphs: `IsPhylogeneticTree n G` says that `G` is
a tree on `Fin (2n - 2)` whose first `n` vertices, the leaves, have degree `1`
and whose remaining vertices have degree `3`, which is the unrooted binary
phylogenetic trees with leaf set `Fin n`. `unrootedTrees n` is the finite set
of them, `cherryCount` counts the pairs of leaves with a common neighbour,
`pitchforkCount` the three-leaf subtrees joined to the rest by one edge, and
`pdaCherryProb` is the PDA law, the uniform one.

The YHK law is defined here by the recursion of the page, `yhkCherryProb`,
because the repository has no unrooted growth model yet: what is *not* stated
below is that this recursion is the law of the cherry count of the tree grown
by attaching each leaf to a uniformly chosen pendant edge. That derivation,
which the source gives in its Section 3, is the one step of the page left
unformalized here, and the pull request says so; everything else the page
states appears below.

Sources: Kwok Pui Choi, Ariadne Thompson and Taoyang Wu, "On cherry and
pitchfork distributions of random rooted and unrooted phylogenetic trees",
Theoretical Population Biology 132 (2020), 1-15,
https://doi.org/10.1016/j.tpb.2020.02.001; read in arXiv:2002.12643, whose
numbering the page uses: Theorems 1, 3, 4, 6, 7 and 8, Corollaries 1 and 2,
Propositions 2 and 4, https://doi.org/10.48550/arXiv.2002.12643.
-/

namespace WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted

open Finset

/-- `G` is an unrooted binary phylogenetic tree with leaf set `Fin n`: a tree
on `Fin (2n - 2)` whose first `n` vertices have degree `1` and whose other
`n - 2` vertices have degree `3`. -/
def IsPhylogeneticTree (n : ℕ) (G : SimpleGraph (Fin (2 * n - 2)))
    [DecidableRel G.Adj] : Prop :=
  G.IsTree ∧ (∀ v : Fin (2 * n - 2), v.val < n → G.degree v = 1) ∧
    (∀ v : Fin (2 * n - 2), n ≤ v.val → G.degree v = 3)

open Classical in
/-- The unrooted binary phylogenetic trees with leaf set `Fin n`; there are
`(2n - 5)!!` of them for `n ≥ 3`. -/
noncomputable def unrootedTrees (n : ℕ) :
    Finset (SimpleGraph (Fin (2 * n - 2))) :=
  {G | IsPhylogeneticTree n G}

open Classical in
/-- The number of cherries of `G`: pairs of distinct leaves adjacent to a
common vertex. -/
noncomputable def cherryCount (n : ℕ) (G : SimpleGraph (Fin (2 * n - 2))) :
    ℕ :=
  #{p : Fin (2 * n - 2) × Fin (2 * n - 2) |
      p.1.val < p.2.val ∧ p.1.val < n ∧ p.2.val < n ∧
        ∃ v, G.Adj v p.1 ∧ G.Adj v p.2}

open Classical in
/-- The number of pitchforks of `G`: internal vertices carrying two leaves
whose third neighbour is an internal vertex carrying one leaf, that is, the
subtrees with exactly three leaves. -/
noncomputable def pitchforkCount (n : ℕ)
    (G : SimpleGraph (Fin (2 * n - 2))) : ℕ :=
  #{v : Fin (2 * n - 2) | n ≤ v.val ∧
      #{u ∈ G.neighborFinset v | u.val < n} = 2 ∧
      ∃ w, G.Adj v w ∧ n ≤ w.val ∧ #{u ∈ G.neighborFinset w | u.val < n} = 1}

open Classical in
/-- The PDA law of the cherry count: the tree is uniform over the unrooted
binary phylogenetic trees with `n` leaves. -/
noncomputable def pdaCherryProb (n k : ℕ) : ℝ :=
  (#{G ∈ unrootedTrees n | cherryCount n G = k} : ℝ) /
    (#(unrootedTrees n) : ℝ)

open Classical in
/-- The PDA law of the pitchfork count. -/
noncomputable def pdaPitchforkProb (n k : ℕ) : ℝ :=
  (#{G ∈ unrootedTrees n | pitchforkCount n G = k} : ℝ) /
    (#(unrootedTrees n) : ℝ)

/-- The YHK law of the cherry count, defined by the recursion of the source:
a tree on `n + 1` leaves has `k` cherries when the tree on `n` leaves had `k`
and the new leaf went to one of the `2k` pendant edges of a cherry, or had
`k - 1` and the new leaf went to one of the other `n - 2k + 2` pendant edges.
The base case is the single tree on three leaves, which has three cherries
counted as pairs, so `yhkCherryProb 3 3 = 1`. -/
noncomputable def yhkCherryProb : ℕ → ℕ → ℝ
  | 3, k => if k = 3 then 1 else 0
  | n + 1, k =>
      if 4 ≤ n + 1 then
        (2 * k : ℝ) / n * yhkCherryProb n k +
          ((n : ℝ) - 2 * k + 2) / n * yhkCherryProb n (k - 1)
      else 0
  | _, _ => 0

/-- **The PDA cherry recursion** (Choi, Thompson and Wu, Theorem 1). For
`n ≥ 4` and `1 < k < n`, the PDA cherry probabilities satisfy
`P(B_{n+1} = k) = (n + 2k - 3)/(2n - 3) P(Bₙ = k) + (n - 2k + 2)/(2n - 3) P(Bₙ = k - 1)`.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15, Theorem 1 (arXiv:2002.12643). -/
theorem_wanted pdaCherryProb_succ (n k : ℕ) (hn : 4 ≤ n) (hk : 1 < k)
    (hkn : k < n) :
    pdaCherryProb (n + 1) k =
      ((n : ℝ) + 2 * k - 3) / (2 * n - 3) * pdaCherryProb n k +
        ((n : ℝ) - 2 * k + 2) / (2 * n - 3) * pdaCherryProb n (k - 1)

/-- **The PDA cherry distribution in closed form** (Choi, Thompson and Wu,
Theorem 1). For `n ≥ 4` and `2 ≤ k ≤ n / 2`,
`P(Bₙ = k) = n! (n-2)! (n-4)! 2^(n-2k) / ((n-2k)! (2n-4)! k! (k-2)!)`.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15, Theorem 1 (arXiv:2002.12643). -/
theorem_wanted pdaCherryProb_eq (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (hkn : 2 * k ≤ n) :
    pdaCherryProb n k =
      (Nat.factorial n * Nat.factorial (n - 2) * Nat.factorial (n - 4) *
          2 ^ (n - 2 * k) : ℝ) /
        (Nat.factorial (n - 2 * k) * Nat.factorial (2 * n - 4) *
          Nat.factorial k * Nat.factorial (k - 2))

/-- **The PDA cherry mean and variance** (Choi, Thompson and Wu, Corollary 1).
For `n ≥ 4` the mean is `n(n-1) / (2(2n-5))` and the variance is
`n(n-1)(n-4)(n-5) / (2 (2n-5)² (2n-7))`.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15, Corollary 1 (arXiv:2002.12643). -/
theorem_wanted pdaCherry_mean_variance (n : ℕ) (hn : 4 ≤ n) :
    (∑ k ∈ range (n + 1), (k : ℝ) * pdaCherryProb n k) =
        (n : ℝ) * (n - 1) / (2 * (2 * n - 5)) ∧
      (∑ k ∈ range (n + 1), ((k : ℝ) -
            (n : ℝ) * (n - 1) / (2 * (2 * n - 5))) ^ 2 * pdaCherryProb n k) =
        (n : ℝ) * (n - 1) * (n - 4) * (n - 5) /
          (2 * (2 * n - 5) ^ 2 * (2 * n - 7))

/-- **The PDA pitchfork mean** (Choi, Thompson and Wu, Proposition 2). For
`n ≥ 6` the mean number of pitchforks is `n(n-1)(n-2) / (2(2n-5)(2n-7))`.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15, Proposition 2 (arXiv:2002.12643). -/
theorem_wanted pdaPitchfork_mean (n : ℕ) (hn : 6 ≤ n) :
    (∑ k ∈ range (n + 1), (k : ℝ) * pdaPitchforkProb n k) =
      (n : ℝ) * (n - 1) * (n - 2) / (2 * (2 * n - 5) * (2 * n - 7))

/-- **The YHK cherry mean and variance** (Choi, Thompson and Wu, Theorem 3 and
Corollary 2). For `n ≥ 4` the mean is `n/3 + 4/((n-1)(n-2))`, and for `n ≥ 5`
the variance is `2n/45 - 4(n² - 3n + 14) / (3 (n-1)² (n-2)²)`.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15, Theorem 3 and Corollary 2 (arXiv:2002.12643). -/
theorem_wanted yhkCherry_mean_variance (n : ℕ) (hn : 5 ≤ n) :
    (∑ k ∈ range (n + 1), (k : ℝ) * yhkCherryProb n k) =
        (n : ℝ) / 3 + 4 / ((n - 1) * (n - 2)) ∧
      (∑ k ∈ range (n + 1), ((k : ℝ) -
            ((n : ℝ) / 3 + 4 / ((n - 1) * (n - 2)))) ^ 2 *
          yhkCherryProb n k) =
        2 * (n : ℝ) / 45 -
          4 * ((n : ℝ) ^ 2 - 3 * n + 14) / (3 * (n - 1) ^ 2 * (n - 2) ^ 2)

/-- **Log-concavity of the cherry distributions** (Choi, Thompson and Wu,
Theorem 6). For `n ≥ 4` and `2 ≤ k ≤ n / 2` both the PDA and the YHK cherry
probability mass functions are strictly log-concave.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15, Theorem 6 (arXiv:2002.12643). -/
theorem_wanted cherryProb_strictLogConcave (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (hkn : 2 * k ≤ n) :
    pdaCherryProb n (k - 1) * pdaCherryProb n (k + 1) <
        pdaCherryProb n k ^ 2 ∧
      yhkCherryProb n (k - 1) * yhkCherryProb n (k + 1) <
        yhkCherryProb n k ^ 2

/-- **The mode of the PDA cherry distribution** (Choi, Thompson and Wu,
Theorem 7). For `n > 8` the PDA cherry probabilities increase up to
`⌈n/4⌉` and decrease after it, so `⌈n/4⌉` is the unique mode.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15, Theorem 7 (arXiv:2002.12643). -/
theorem_wanted pdaCherryProb_mode (n : ℕ) (hn : 8 < n) :
    (∀ k, 2 ≤ k → k ≤ (n + 3) / 4 → pdaCherryProb n (k - 1) <
        pdaCherryProb n k) ∧
      ∀ k, (n + 3) / 4 ≤ k → 2 * k ≤ n →
        pdaCherryProb n (k + 1) < pdaCherryProb n k

/-- **The YHK law favours more cherries** (Choi, Thompson and Wu, Theorem 8).
For `n ≥ 6` the ratio of the YHK to the PDA cherry probability is strictly
increasing in the number of cherries.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15, Theorem 8 (arXiv:2002.12643). -/
theorem_wanted yhk_div_pda_strictMono (n k : ℕ) (hn : 6 ≤ n) (hk : 2 ≤ k)
    (hkn : 2 * (k + 1) ≤ n) :
    yhkCherryProb n k / pdaCherryProb n k <
      yhkCherryProb n (k + 1) / pdaCherryProb n (k + 1)

end WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted
