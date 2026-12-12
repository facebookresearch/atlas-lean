/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card

/-!
# Sizes of the k-th Robinson–Foulds and NNI neighbourhoods

Unrooted binary phylogenetic trees on `n` labelled leaves, up to label-preserving isomorphism, with
the Robinson–Foulds distance and the nearest neighbour interchange (NNI) distance. For each fixed
`k`, the number of trees at distance exactly `k` from a given tree is `2^k n^k / k!` to first order
in either metric, with a tree-dependent correction of relative order `1 / n` (de Jong, McLeod and
Steel 2016).
-/

@[expose] public section

namespace WantedExt.Biology.TreeNeighbourhoodSizesWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits

/-- `UB(n)`: the unrooted binary phylogenetic trees with leaves labelled bijectively by `Fin n`,
up to label-preserving isomorphism (`UnrootedBinaryTree.Iso`). -/
abbrev UB (n : ℕ) := Quot (UnrootedBinaryTree.Iso (X := Fin n))

/-- The number of non-trivial splits in exactly one of two trees of `UB(n)` (`rfDist`, counted from
the leaf `a`; the value does not depend on `a`). It is twice the Robinson–Foulds distance
`δ_RF(T₁, T₂) = ½ |Σ(T₁) \ Σ(T₂)| + ½ |Σ(T₂) \ Σ(T₁)|` of de Jong, McLeod and Steel (Section 3),
where `Σ(T)` is the set of non-trivial splits of `T`. -/
noncomputable def splitDifference {n : ℕ} (a : Fin n) : UB n → UB n → ℕ :=
  Quot.lift₂ (fun T T' => rfDist a T T')
    (fun T _ _ h => by simp only [rfDist, clusterSet_eq_of_iso h a])
    (fun _ _ T' h => by simp only [rfDist, clusterSet_eq_of_iso h a])

/-- The `k`-th Robinson–Foulds neighbourhood `N^k_RF(T)`: the trees `T'` of `UB(n)` with
`δ_RF(T, T') = k`, that is, with exactly `2 k` non-trivial splits in exactly one of `T` and
`T'`. -/
def rfNeighbourhood {n : ℕ} (a : Fin n) (T : UB n) (k : ℕ) : Set (UB n) :=
  {T' | splitDifference a T T' = 2 * k}

/-- **Nearest neighbour interchange.** `T'` is obtained from `T` by one NNI operation: there
are an edge `{x, y}` of `T`, a neighbour `z₁ ≠ y` of `x` and a neighbour `z₃ ≠ x` of `y` such
that `T'` is, up to a label-preserving bijection `e` of the vertices, the tree obtained from `T` by
deleting the edges `{x, z₁}` and `{y, z₃}` and inserting the edges `{x, z₃}` and `{y, z₁}`. This
swaps the subtrees rooted at `z₁` and `z₃` across the edge `{x, y}` (de Jong, McLeod and Steel,
Section 4). -/
def IsNNI {X : Type} (T T' : UnrootedBinaryTree X) : Prop :=
  ∃ (x y z₁ z₃ : T.V) (e : T.V ≃ T'.V),
    T.G.Adj x y ∧ T.G.Adj x z₁ ∧ z₁ ≠ y ∧ T.G.Adj y z₃ ∧ z₃ ≠ x ∧
    (∀ a, e (T.label a) = T'.label a) ∧
    ∀ u v, T'.G.Adj (e u) (e v) ↔
      (T.G.Adj u v ∧ s(u, v) ≠ s(x, z₁) ∧ s(u, v) ≠ s(y, z₃)) ∨
        s(u, v) = s(x, z₃) ∨ s(u, v) = s(y, z₁)

/-- The NNI graph on `UB(n)`: two distinct trees are adjacent when one is obtained from the other
by a nearest neighbour interchange (`IsNNI`), that is, when they are first NNI neighbours. -/
def nniGraph (n : ℕ) : SimpleGraph (UB n) :=
  SimpleGraph.fromRel fun q q' => ∃ T T', Quot.mk _ T = q ∧ Quot.mk _ T' = q' ∧ IsNNI T T'

/-- The `k`-th NNI neighbourhood `N^k_NNI(T)`: the trees of `UB(n)` at distance exactly `k` from
`T` in the NNI graph, that is, at NNI distance `δ_NNI(T, T') = k`, the least number of nearest
neighbour interchanges turning `T` into `T'`. -/
noncomputable def nniNeighbourhood {n : ℕ} (T : UB n) (k : ℕ) : Set (UB n) :=
  {T' | (nniGraph n).dist T T' = k}

/-- The first-order term `2^k n^k / k!`. -/
noncomputable def leadingTerm (k n : ℕ) : ℝ := 2 ^ k * (n : ℝ) ^ k / k.factorial

/-- **Asymptotic size of the k-th Robinson–Foulds and NNI neighbourhoods** (de Jong, McLeod and
Steel). Let `UB(n)` be the unrooted binary phylogenetic trees with `n` labelled leaves. For each
fixed `k ≥ 1` there is a constant `K` such that, for every `n ≥ 4` and every `T ∈ UB(n)`,

`|N^k_RF(T)| = (2^k n^k / k!) (1 + C_{T,k} n⁻¹ + E)` and
`|N^k_NNI(T)| = (2^k n^k / k!) (1 + D_{T,k} n⁻¹ + E')`

for some reals `C_{T,k}` and `D_{T,k}` with `-(5 k² + 7 k) / 4 ≤ C_{T,k} ≤ 4 k² - 7 k` and
`-3 k (k + 1) / 2 ≤ D_{T,k} ≤ 3 k (k - 2)`, and errors `|E|, |E'| ≤ K n⁻²`. Here `N^k_RF(T)` and
`N^k_NNI(T)` are the trees at Robinson–Foulds and NNI distance exactly `k` from `T`
(`rfNeighbourhood`, counted from the leaf `0`, and `nniNeighbourhood`). The implied constant in
`O(n⁻²)` depends only on `k`, as the source's proofs give.

Source: J. V. de Jong, J. C. McLeod and M. Steel, *Neighborhoods of phylogenetic trees: exact and
asymptotic counts*, SIAM Journal on Discrete Mathematics 30 (2016), 2265–2287,
doi:10.1137/15M1035070; numbering as in arXiv:1508.03774, Theorem 3.1 (Robinson–Foulds) and
Theorem 4.1 (NNI). -/
theorem_wanted card_neighbourhood_asymptotics (k : ℕ) (hk : 1 ≤ k) :
    ∃ K : ℝ, ∀ (n : ℕ) (hn : 4 ≤ n) (T : UB n),
      (∃ C : ℝ, -(5 * (k : ℝ) ^ 2 + 7 * k) / 4 ≤ C ∧ C ≤ 4 * (k : ℝ) ^ 2 - 7 * k ∧
        |((rfNeighbourhood ⟨0, by omega⟩ T k).ncard : ℝ) - leadingTerm k n * (1 + C / n)| ≤
          K * leadingTerm k n / (n : ℝ) ^ 2) ∧
      (∃ D : ℝ, -(3 * (k : ℝ) * (k + 1)) / 2 ≤ D ∧ D ≤ 3 * (k : ℝ) * (k - 2) ∧
        |((nniNeighbourhood T k).ncard : ℝ) - leadingTerm k n * (1 + D / n)| ≤
          K * leadingTerm k n / (n : ℝ) ^ 2)

end WantedExt.Biology.TreeNeighbourhoodSizesWanted
