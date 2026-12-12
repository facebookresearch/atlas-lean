/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.CherryDistribution
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The second SPR neighbourhood of an unrooted binary phylogenetic tree

A *subtree prune and regraft* (SPR) operation on an unrooted binary phylogenetic tree `T` on `n`
labelled leaves deletes an edge `e = {u, v}`, leaving the components `Tᵤ` and `T_v`, subdivides
an edge `f` of `T_v` by a new vertex `w`, adds the edge `{w, u}` and suppresses `v`; `e` is the
cut edge and `f` the join edge. Two trees are first SPR neighbours when one SPR operation takes
one to the other, `δ_SPR` is the distance in the graph on `UB(n)` whose edges join first SPR
neighbours, and `N²_SPR(T)` is the set of trees at distance exactly two from `T`.

The size `2 (n - 3) (2 n - 7)` of the first SPR neighbourhood depends only on `n`, and so do the
sizes of the Robinson–Foulds and the nearest-neighbour-interchange neighbourhoods at distance
two, through `n` and the number of cherries. The results stated here show that the second SPR
neighbourhood behaves differently: already its leading term depends on finer features of the
shape of `T`.

* `secondSPRCard_le` (Corollary 6.3): `|N²_SPR(T)| ≤ 4 (n - 3)² (2 n - 7)²` for every
  `T ∈ UB(n)` with `n ≥ 3`.
* `secondSPRCard_caterpillar` and `secondSPRCard_balanced` (Theorem 6.1): along any sequence of
  caterpillars with growing leaf number, `|N²_SPR(T)| = n⁴ / 2 + O(n³)`, and along any sequence
  of balanced trees, `|N²_SPR(T)| = n⁴ / 3 + O(n³)`.
* `secondSPRCard_typeI` and `secondSPRCard_typeII` (Theorem 6.2): the Type I and Type II trees
  on `n = 3 m` leaves (`m ≥ 3`) of Figures 6.2 and 6.3 both have exactly three cherries, yet
  `|N²_SPR(T)| = n⁴ / 2 + O(n³)` for Type I and `23 n⁴ / 54 + O(n³)` for Type II. So the leading
  term of `|N²_SPR(T)|` is not a function of the number of leaves and the number of cherries
  alone.

Asymptotics in the number of leaves are stated along a strictly monotone sequence of leaf
numbers, since balanced trees, and the Type I and Type II trees, exist only for some `n`.

## References

* J. V. de Jong, J. C. McLeod and M. Steel, *Neighbourhoods of phylogenetic trees: exact and
  asymptotic counts*, arXiv:1508.03774 (2015), Section 2 (cherries, caterpillars, balanced
  trees) and Section 6 (SPR operations, Theorems 6.1 and 6.2, Corollary 6.3),
  <https://doi.org/10.48550/arXiv.1508.03774>. Published version: SIAM Journal on Discrete
  Mathematics 30 (2016) 2265–2287, <https://doi.org/10.1137/15m1035070>.
* B. L. Allen and M. Steel, *Subtree transfer operations and their induced metrics on
  evolutionary trees*, Annals of Combinatorics 5 (2001), 1–13 (the size of the first SPR
  neighbourhood).
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.ComputationalBiology.SecondSPRNeighbourhoodWanted

open Asymptotics Filter
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted

variable {X : Type}

/-! ### SPR operations -/

/-- **One subtree prune and regraft operation.** `T'` is obtained from `T` by deleting the cut
edge `e = {u, v}`, where `v` is internal with neighbours `u`, `v₁` and `v₂`; subdividing the
join edge `f = {p, q}`, an edge of the component of `v` in `T - e`, by a new vertex `w`; adding
the edge `{w, u}`; and suppressing `v`.

The operation removes the vertex `v` and adds the vertex `w`, so the two vertex sets correspond
under a bijection `φ : T.V ≃ T'.V` carrying `v` to `w`. Away from `v` the two trees have the
same edges, except that the join edge `{p, q}` is gone and the suppression of `v` has created
the edge `{v₁, v₂}`; and `w` is joined to exactly `u`, `p` and `q`. That `p` and `q` lie in the
component of `v` is written as `d(u, p) = d(v, p) + 1` and `d(u, q) = d(v, q) + 1`.

Join edges incident to `v` are left out: subdividing one of them and suppressing `v` gives back
a tree isomorphic to `T`, which `sprGraph` ignores as a loop. -/
def IsSPRStep (T T' : UnrootedBinaryTree X) : Prop :=
  ∃ (u v v₁ v₂ p q : T.V) (φ : T.V ≃ T'.V),
    T.G.Adj u v ∧ T.G.Adj v v₁ ∧ T.G.Adj v v₂ ∧ v₁ ≠ u ∧ v₂ ≠ u ∧ v₁ ≠ v₂ ∧
    T.G.Adj p q ∧ p ≠ v ∧ q ≠ v ∧
    T.G.dist u p = T.G.dist v p + 1 ∧ T.G.dist u q = T.G.dist v q + 1 ∧
    (∀ x : X, (T'.label x : T'.V) = φ (T.label x : T.V)) ∧
    (∀ a b : T.V, a ≠ v → b ≠ v → (T'.G.Adj (φ a) (φ b) ↔
      ((T.G.Adj a b ∧ ¬(a = p ∧ b = q) ∧ ¬(a = q ∧ b = p)) ∨
        (a = v₁ ∧ b = v₂) ∨ (a = v₂ ∧ b = v₁)))) ∧
    ∀ a : T.V, a ≠ v → (T'.G.Adj (φ v) (φ a) ↔ (a = u ∨ a = p ∨ a = q))

/-- The **SPR graph** on `UB(n)`: one vertex for each unrooted binary phylogenetic tree on the
`n` labelled leaves, up to label-preserving isomorphism, with an edge between two trees when one
is obtained from the other by a single SPR operation. -/
def sprGraph (n : ℕ) : SimpleGraph (TreeClass n) :=
  SimpleGraph.fromRel fun q q' => ∃ T T' : UnrootedBinaryTree (Fin n),
    Quot.mk _ T = q ∧ Quot.mk _ T' = q' ∧ IsSPRStep T T'

/-- The **SPR distance** `δ_SPR` between two trees on `n` leaves: their distance in the SPR
graph. -/
noncomputable def sprDist (n : ℕ) (q q' : TreeClass n) : ℕ := (sprGraph n).dist q q'

/-- The **second SPR neighbourhood** `N²_SPR(T)`: the trees on the same leaves at SPR distance
exactly two from `T`. -/
def secondSPRNeighbourhood {n : ℕ} (T : UnrootedBinaryTree (Fin n)) : Set (TreeClass n) :=
  {q | sprDist n (Quot.mk _ T) q = 2}

/-- The size `|N²_SPR(T)|` of the second SPR neighbourhood of `T`. -/
noncomputable def secondSPRCard {n : ℕ} (T : UnrootedBinaryTree (Fin n)) : ℕ :=
  (secondSPRNeighbourhood T).ncard

/-! ### Tree shapes -/

/-- The number of leaves of `T` adjacent to the vertex `v`. -/
noncomputable def leafDegree (T : UnrootedBinaryTree X) (v : T.V) : ℕ :=
  Nat.card {x : X // T.G.Adj (T.label x : T.V) v}

/-- `T` is a **caterpillar**: the subgraph induced by its internal vertices, those of degree
other than one, is a path. -/
def IsCaterpillar (T : UnrootedBinaryTree X) : Prop :=
  ∃ k : ℕ, Nonempty (T.G.induce {v : T.V | T.G.degree v ≠ 1} ≃g SimpleGraph.pathGraph k)

/-- `T` is **balanced**: all its leaves are equidistant from a single vertex, or from a single
edge, the distance from a leaf to an edge being the smaller of its distances to the two
endpoints. -/
def IsBalanced (T : UnrootedBinaryTree X) : Prop :=
  (∃ (c : T.V) (d : ℕ), ∀ x : X, T.G.dist c (T.label x : T.V) = d) ∨
    ∃ (c c' : T.V) (d : ℕ), T.G.Adj c c' ∧
      ∀ x : X, min (T.G.dist c (T.label x : T.V)) (T.G.dist c' (T.label x : T.V)) = d

/-- `z` lies strictly between `s` and `t`: it is a vertex of the path from `s` to `t` other than
its two ends. -/
def StrictlyBetween (T : UnrootedBinaryTree X) (s t z : T.V) : Prop :=
  z ≠ s ∧ z ≠ t ∧ T.G.dist s z + T.G.dist z t = T.G.dist s t

/-- A **Type I** tree on `n = 3 m` leaves (Figure 6.2 of the source): the parents `a`, `b` and
`d` of its three cherries and the internal vertex `c` adjacent to no leaf satisfy `a` and `b`
are adjacent to `c`, and `c` is joined to `d` by a path of `n - 5` edges whose `n - 6` interior
vertices each carry one pendant leaf. -/
def IsTypeI (m : ℕ) (T : UnrootedBinaryTree X) : Prop :=
  Nat.card X = 3 * m ∧ ∃ a b c d : T.V,
    a ≠ b ∧ leafDegree T a = 2 ∧ leafDegree T b = 2 ∧ leafDegree T d = 2 ∧
      leafDegree T c = 0 ∧ T.G.Adj a c ∧ T.G.Adj b c ∧ T.G.dist c d = 3 * m - 5 ∧
      ∀ z : T.V, StrictlyBetween T c d z → leafDegree T z = 1

/-- A **Type II** tree on `n = 3 m` leaves (Figure 6.3 of the source): the parents `a`, `b` and
`d` of its three cherries and the internal vertex `c` adjacent to no leaf satisfy that `c` is
joined to each of `a`, `b` and `d` by a path of `m - 1` edges whose `m - 2` interior vertices
each carry one pendant leaf. -/
def IsTypeII (m : ℕ) (T : UnrootedBinaryTree X) : Prop :=
  Nat.card X = 3 * m ∧ ∃ a b c d : T.V,
    a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ leafDegree T a = 2 ∧ leafDegree T b = 2 ∧ leafDegree T d = 2 ∧
      leafDegree T c = 0 ∧ T.G.dist c a = m - 1 ∧ T.G.dist c b = m - 1 ∧
      T.G.dist c d = m - 1 ∧
      ∀ z : T.V, StrictlyBetween T c a z ∨ StrictlyBetween T c b z ∨ StrictlyBetween T c d z →
        leafDegree T z = 1

/-! ### The theorems -/

/-- **The second SPR neighbourhood has at most `4 (n - 3)² (2 n - 7)²` trees (Corollary 6.3).**
Every tree on `n ≥ 3` leaves has `2 (n - 3) (2 n - 7)` first SPR neighbours (Allen and Steel),
so at most that number squared lies at SPR distance two.

Source: J. V. de Jong, J. C. McLeod and M. Steel, *Neighbourhoods of phylogenetic trees: exact
and asymptotic counts*, arXiv:1508.03774 (2015), Corollary 6.3. -/
public theorem_wanted secondSPRCard_le {n : ℕ} (hn : 3 ≤ n) (T : UnrootedBinaryTree (Fin n)) :
    (secondSPRCard T : ℝ) ≤ 4 * ((n : ℝ) - 3) ^ 2 * (2 * (n : ℝ) - 7) ^ 2

/-- **The second SPR neighbourhood of a caterpillar has `n⁴ / 2 + O(n³)` trees
(Theorem 6.1(i)).** Stated along an arbitrary strictly increasing sequence `N` of leaf numbers
and caterpillars `T i` on `N i` leaves.

Source: J. V. de Jong, J. C. McLeod and M. Steel, *Neighbourhoods of phylogenetic trees: exact
and asymptotic counts*, arXiv:1508.03774 (2015), Theorem 6.1(i). -/
public theorem_wanted secondSPRCard_caterpillar (N : ℕ → ℕ) (hN : StrictMono N)
    (T : (i : ℕ) → UnrootedBinaryTree (Fin (N i))) (hT : ∀ i, IsCaterpillar (T i)) :
    (fun i : ℕ => (secondSPRCard (T i) : ℝ) - (N i : ℝ) ^ 4 / 2)
      =O[atTop] fun i : ℕ => (N i : ℝ) ^ 3

/-- **The second SPR neighbourhood of a balanced tree has `n⁴ / 3 + O(n³)` trees
(Theorem 6.1(ii)).** Stated along an arbitrary strictly increasing sequence `N` of leaf numbers
and balanced trees `T i` on `N i` leaves.

Source: J. V. de Jong, J. C. McLeod and M. Steel, *Neighbourhoods of phylogenetic trees: exact
and asymptotic counts*, arXiv:1508.03774 (2015), Theorem 6.1(ii). -/
public theorem_wanted secondSPRCard_balanced (N : ℕ → ℕ) (hN : StrictMono N)
    (T : (i : ℕ) → UnrootedBinaryTree (Fin (N i))) (hT : ∀ i, IsBalanced (T i)) :
    (fun i : ℕ => (secondSPRCard (T i) : ℝ) - (N i : ℝ) ^ 4 / 3)
      =O[atTop] fun i : ℕ => (N i : ℝ) ^ 3

/-- **The second SPR neighbourhood of a Type I tree has `n⁴ / 2 + O(n³)` trees
(Theorem 6.2, first half).** Stated along an arbitrary strictly increasing sequence `M` of
values `m ≥ 3` and Type I trees `T i` on `n = 3 M i` leaves.

Source: J. V. de Jong, J. C. McLeod and M. Steel, *Neighbourhoods of phylogenetic trees: exact
and asymptotic counts*, arXiv:1508.03774 (2015), Theorem 6.2. -/
public theorem_wanted secondSPRCard_typeI (M : ℕ → ℕ) (hM : StrictMono M) (hM3 : ∀ i, 3 ≤ M i)
    (T : (i : ℕ) → UnrootedBinaryTree (Fin (3 * M i))) (hT : ∀ i, IsTypeI (M i) (T i)) :
    (fun i : ℕ => (secondSPRCard (T i) : ℝ) - ((3 * M i : ℕ) : ℝ) ^ 4 / 2)
      =O[atTop] fun i : ℕ => ((3 * M i : ℕ) : ℝ) ^ 3

/-- **The second SPR neighbourhood of a Type II tree has `23 n⁴ / 54 + O(n³)` trees
(Theorem 6.2, second half).** Stated along an arbitrary strictly increasing sequence `M` of
values `m ≥ 3` and Type II trees `T i` on `n = 3 M i` leaves. Type I and Type II trees have the
same number of leaves and the same number of cherries, namely three, so with
`secondSPRCard_typeI` this shows that the leading term of `|N²_SPR(T)|` is not determined by
those two numbers.

Source: J. V. de Jong, J. C. McLeod and M. Steel, *Neighbourhoods of phylogenetic trees: exact
and asymptotic counts*, arXiv:1508.03774 (2015), Theorem 6.2. -/
public theorem_wanted secondSPRCard_typeII (M : ℕ → ℕ) (hM : StrictMono M) (hM3 : ∀ i, 3 ≤ M i)
    (T : (i : ℕ) → UnrootedBinaryTree (Fin (3 * M i))) (hT : ∀ i, IsTypeII (M i) (T i)) :
    (fun i : ℕ => (secondSPRCard (T i) : ℝ) - 23 * ((3 * M i : ℕ) : ℝ) ^ 4 / 54)
      =O[atTop] fun i : ℕ => ((3 * M i : ℕ) : ℝ) ^ 3

end WantedExt.Biology.ComputationalBiology.SecondSPRNeighbourhoodWanted
