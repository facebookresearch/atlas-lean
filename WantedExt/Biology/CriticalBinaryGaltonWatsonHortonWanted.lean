/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.HortonPruning
public import MathlibExt.Probability.BranchingProcess.Binary
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Horton self-similarity of the critical binary Galton–Watson tree

Statements of §5.1 of Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical
theory of Horton laws*, arXiv:1905.02629v2 (Probability Surveys 17 (2020) 1–213): Theorem 4
(after Burd, Waymire and Winn), Proposition 6, Theorem 5, Corollary 2, equation (65) and
Theorem 8.

## Trees

A finite planted tree is described by the vertex at the top of its stem (the edge at the root)
and the planted subtrees above the children of that vertex. An `OrderedTree` keeps the children
in order (a planar embedding); a `PlantedTree` forgets that order. The empty tree `φ` of the
source is `none : Option PlantedTree`. `PlantedTree` also contains trees with vertices of one
child; every law in the statements is concentrated on trees without them, the reduced trees of
the source's space `𝒯^|`.

Horton–Strahler orders follow the hierarchical rule (4) of the source, equivalent to the
definition by pruning (Definition 4) on reduced trees. A branch is a maximal connected set of
vertices and edges of one order (Definition 5); it is recorded by its order, the complete subtree
at its initial vertex and the orders of the side branches that join it. In a binary tree the side
branches joining a branch of order `j` at its vertices are the children of order `i < j` whose
sibling has order `j`, as in Definition 6, so `N_{i,j}` counts the vertices whose two children
have orders `i < j`. Side branches are defined for every tree, but the mean self-similarity
notions of §3.3 concern measures on binary trees only.

## Laws

A probability measure on trees is a `Measure PlantedTree` (every set is measurable); its
conditional law given order `K` is `μ[|orderSet K]` (the zero measure when that order has
probability zero). The Galton–Watson law `gwLaw ν` with offspring law `ν` (`q_k = ν {k}`) is the
law of the unordered shape of the plane Galton–Watson tree, series-reduced: the plane tree `t`
has probability `∏_v q_{k_v}`; the total mass is the probability that the tree is finite. For
`q₁ = 0` the plane tree has no vertex with one child, series reduction changes nothing, and this
is the source's `𝒢𝒲({q_k})` on `𝒯^|` (§2.8).
-/

@[expose] public section

namespace WantedExt.Biology.CriticalBinaryGaltonWatsonHortonWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.GaltonWatson
open scoped ENNReal NNReal

/-! ### Planted trees -/

/-- A finite planted plane tree, given by the vertex at the top of its stem: `node cs` is that
vertex with the planted subtrees `cs` above its children, in left-to-right order. `node []` is
the tree with one edge, from the root to a leaf.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §2.1 (planted trees with a planar embedding, the space 𝒯_plane^|). -/
inductive OrderedTree where
  /-- The top vertex of the stem, with the ordered list of the planted subtrees above its
  children. -/
  | node : List OrderedTree → OrderedTree

/-- One change of planar embedding: permute the children of the top vertex, or change the
embedding inside the subtree above one child.

Source: introduced here, for the change of planar embedding of Y. Kovchegov and I. Zaliapin, *Random
self-similar trees: A mathematical theory of Horton laws*, arXiv:1905.02629v2, §2.1. -/
inductive Reorder : OrderedTree → OrderedTree → Prop
  /-- Permute the children of the top vertex. -/
  | perm {cs ds : List OrderedTree} : cs.Perm ds → Reorder (.node cs) (.node ds)
  /-- Change the embedding inside the subtree above one child. -/
  | inside (pre post : List OrderedTree) {c d : OrderedTree} :
      Reorder c d → Reorder (.node (pre ++ c :: post)) (.node (pre ++ d :: post))

/-- A finite nonempty planted rooted tree with no planar embedding: an `OrderedTree` up to the
order of the children at each vertex.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §2.1 (the space 𝒯^| of planted trees without planar embedding); trees
with vertices of one child are included here. -/
def PlantedTree : Type := Quot Reorder

/-- The unordered tree of a drawing.

Source: introduced here. -/
def PlantedTree.mk (t : OrderedTree) : PlantedTree := Quot.mk Reorder t

/-- Recursion over a drawing in which each vertex sees, for every child, the unordered planted
subtree above that child together with the value computed there.

Source: introduced here. -/
def OrderedTree.para {β : Type*} (f : Multiset (PlantedTree × β) → β) : OrderedTree → β
  | .node cs => f (Multiset.ofList (cs.map fun c => (PlantedTree.mk c, para f c)))

/-- The recursion `OrderedTree.para` does not depend on the planar embedding.

Source: derived here. -/
theorem OrderedTree.para_reorder {β : Type*} (f : Multiset (PlantedTree × β) → β)
    {s t : OrderedTree} (h : Reorder s t) : s.para f = t.para f := by
  induction h with
  | perm h =>
    simp only [para]
    exact congrArg f (Multiset.coe_eq_coe.mpr (h.map _))
  | @inside pre post c d h ih =>
    have hm : PlantedTree.mk c = PlantedTree.mk d := Quot.sound h
    simp only [para, List.map_append, List.map_cons, ih, hm]

/-- Recursion over an unordered planted tree: at a vertex, `f` receives the multiset of pairs
(planted subtree above a child, value computed at that child).

Source: introduced here. -/
def PlantedTree.para {β : Type*} (f : Multiset (PlantedTree × β) → β) : PlantedTree → β :=
  Quot.lift (OrderedTree.para f) fun _ _ h => OrderedTree.para_reorder f h

/-- Attach the planted tree `c` as one more child of the top vertex.

Source: introduced here. -/
def OrderedTree.graft (c : OrderedTree) : OrderedTree → OrderedTree
  | .node ds => .node (c :: ds)

/-- Attach the planted tree `c` as one more child of the top vertex of `t`.

Source: introduced here. -/
def PlantedTree.graft : PlantedTree → PlantedTree → PlantedTree :=
  Quot.map₂ OrderedTree.graft
    (fun c _ _ h => by
      cases h with
      | perm h => exact .perm (h.cons c)
      | inside pre post h => exact .inside (c :: pre) post h)
    (fun _ _ t h => by
      cases t with
      | node ds => exact .inside [] ds h)

instance instLeftCommutativeGraft : LeftCommutative PlantedTree.graft where
  left_comm a b t := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction t using Quot.ind with | _ t =>
    cases t with
    | node ds => exact Quot.sound (.perm (.swap b a ds))

/-- The tree with one edge, from the root to a leaf.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §2.4 (the tree of ℋ₁, a root with one leaf descendant). -/
def PlantedTree.leaf : PlantedTree := PlantedTree.mk (.node [])

/-- The planted tree whose top vertex has the children with planted subtrees `m`.

Source: introduced here. -/
def PlantedTree.node (m : Multiset PlantedTree) : PlantedTree :=
  m.foldr PlantedTree.graft PlantedTree.leaf

/-- The element of a multiset with exactly one element; `none` for any other multiset.

Source: introduced here. -/
def theOnly {α : Type*} (m : Multiset α) : Option α :=
  Quot.liftOn m (fun l => if l.length = 1 then l.head? else none) fun l₁ l₂ (h : l₁.Perm l₂) => by
    simp only [h.length_eq]
    split_ifs with hl
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
      rw [List.perm_singleton.mp h]
    · rfl

/-- Series reduction (Definition 2 of the source): each non-root vertex with exactly one child
is removed and its two edges are merged.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 2. -/
def PlantedTree.reduce : PlantedTree → PlantedTree :=
  PlantedTree.para fun m =>
    let s := m.map Prod.snd
    (theOnly s).getD (PlantedTree.node s)

/-- Horton pruning `ℛ` (Definition 3 of the source) of a nonempty tree: delete the leaves with
their parental edges, then series-reduce. The tree with one edge prunes to the empty tree
`none`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 3. -/
def PlantedTree.prune : PlantedTree → Option PlantedTree :=
  PlantedTree.para fun m =>
    if Multiset.card m = 0 then none
    else
      let s := m.filterMap Prod.snd
      some ((theOnly s).getD (PlantedTree.node s))

/-- Horton pruning on trees with the empty tree: `ℛ(φ) = φ`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 3. -/
def pruneOpt (t : Option PlantedTree) : Option PlantedTree :=
  t.bind PlantedTree.prune

/-- Every vertex other than the root has either no child or two children: a binary tree.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §2.1 (the binary trees ℬ𝒯^|). -/
def PlantedTree.IsBinary : PlantedTree → Prop :=
  PlantedTree.para fun m => (Multiset.card m = 0 ∨ Multiset.card m = 2) ∧ ∀ c ∈ m, c.2

/-! ### Horton–Strahler orders and branches -/

/-- The Horton–Strahler order of a vertex from the multiset `m` of the orders of its children
(rule (4) of the source): a leaf has order `1`; otherwise, with `r` the largest order of a
child, the vertex has order `r` if exactly one child has order `r`, and `r + 1` otherwise.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §2.5, rule (4). -/
def orderStep (m : Multiset ℕ) : ℕ :=
  if m = 0 then 1 else if m.count m.sup = 1 then m.sup else m.sup + 1

/-- The Horton–Strahler order `ord(T)` of a nonempty tree: the order of the top vertex of its
stem, by rule (4) of the source.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §2.5, rule (4), and Definition 5(2). -/
def order : PlantedTree → ℕ :=
  PlantedTree.para fun m => orderStep (m.map Prod.snd)

/-- The trees of Horton–Strahler order `K`, the source's `ℋ_K`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §2.4 and §3.1 (the subspaces ℋ_K). -/
def orderSet (K : ℕ) : Set PlantedTree := {t | order t = K}

/-- A branch of a tree (Definition 5 of the source): its Horton–Strahler order, the complete
subtree at its initial vertex (the planted subtree above that vertex), and the orders of the side
branches that join it, listed from its initial vertex towards its terminal vertex (those joining
at one vertex in increasing order).

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definitions 5 and 6 and §2.6. -/
structure Branch where
  /-- The Horton–Strahler order of the branch. -/
  order : ℕ
  /-- The complete subtree at the initial vertex of the branch. -/
  subtree : PlantedTree
  /-- The orders of the side branches joining the branch, from its initial vertex upwards. -/
  sides : List ℕ

/-- The step of `branchData` at a vertex `u` of order `o`, from its children. A child of order
`o` continues the branch of `u`; every other child starts a branch of lower order. The children
whose order is less than the largest order of a child are the side branches that join the branch
of `u` at `u`. The value is the list of side-branch orders of the branch of `u` from `u` upwards,
and the branches whose initial vertex lies strictly above `u` and outside the branch of `u`.

Source: introduced here, to compute the branches of Y. Kovchegov and I. Zaliapin, *Random
self-similar trees: A mathematical theory of Horton laws*, arXiv:1905.02629v2, Definitions 5 and 6.
-/
def branchStep (m : Multiset (PlantedTree × (List ℕ × Multiset Branch))) :
    List ℕ × Multiset Branch :=
  let orders := m.map fun c => order c.1
  let o := orderStep orders
  let cont := (theOnly ((m.filter fun c => order c.1 = o).map fun c => c.2.1)).getD []
  ((orders.filter (· < orders.sup)).sort (· ≤ ·) ++ cont,
    (m.map fun c => c.2.2).sum +
      (m.filter fun c => order c.1 < o).map fun c => ⟨order c.1, c.1, c.2.1⟩)

/-- At the top vertex of the stem: the side-branch orders of the branch of maximal order, and
the other branches.

Source: introduced here, to compute the branches of Y. Kovchegov and I. Zaliapin, *Random
self-similar trees: A mathematical theory of Horton laws*, arXiv:1905.02629v2, Definitions 5 and 6.
-/
def branchData : PlantedTree → List ℕ × Multiset Branch :=
  PlantedTree.para branchStep

/-- All branches of a nonempty tree, the branch of maximal order `ord(T)` (which contains the
stem and whose complete subtree is the whole tree) included.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 5(4)–(6). -/
def branches (t : PlantedTree) : Multiset Branch :=
  (branchData t).2 + {⟨order t, t, (branchData t).1⟩}

/-- `N_j[T]`: the number of branches of order `j`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §3.3 (the branch numbers N_k[T]). -/
def branchCount (t : PlantedTree) (j : ℕ) : ℕ :=
  ((branches t).filter fun b => b.order = j).card

/-- `N_{i,j}[T]`: the number of side branches with Tokunaga index `{i, j}` (Definition 6 and
§3.3 of the source), that is, branches of order `i` that join a branch of order `j`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 6 and §3.3 (the side-branch numbers N_{i,j}[T]). -/
def sideBranchCount (t : PlantedTree) (i j : ℕ) : ℕ :=
  (((branches t).filter fun b => b.order = j).map fun b => b.sides.count i).sum

open scoped Classical in
/-- The number of complete subtrees of order `K` of `t` (Definition 5(6) of the source: the
subtrees at the initial vertices of the branches of order `K`) that equal `τ`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 5(6). -/
noncomputable def completeSubtreeCount (t : PlantedTree) (K : ℕ) (τ : PlantedTree) : ℕ :=
  ((branches t).filter fun b => b.order = K ∧ b.subtree = τ).card

/-! ### Self-similarity -/

/-- Every set of trees is measurable.

Source: introduced here. -/
instance instMeasurableSpacePlantedTree : MeasurableSpace PlantedTree := ⊤

/-- Every set of drawings is measurable.

Source: introduced here. -/
instance instMeasurableSpaceOrderedTree : MeasurableSpace OrderedTree := ⊤

/-- Horton prune-invariance (Definition 8 of the source): with `ν = ℛ_*(μ)`,
`ν(τ | τ ≠ φ) = μ(τ)` for every nonempty tree `τ`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 8. -/
def HortonPruneInvariant (μ : Measure PlantedTree) : Prop :=
  ∀ τ : PlantedTree, μ {t | t.prune = some τ} / μ {t | t.prune ≠ none} = μ {τ}

/-- `μ_K^H(τ)` (before Definition 9 of the source): the probability that a complete subtree of
order `K`, chosen uniformly among those of a tree drawn from `μ` conditioned on order `H`, is
`τ`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §3.1, before Definition 9. -/
noncomputable def completeSubtreeLaw (μ : Measure PlantedTree) (H K : ℕ) (τ : PlantedTree) :
    ℝ≥0∞ :=
  ∫⁻ t, (completeSubtreeCount t K τ : ℝ≥0∞) / branchCount t K ∂μ[|orderSet H]

/-- Coordination (Definition 9 of the source): `μ_K^H(τ) = μ_K(τ)` for all `K ≥ 1`, `H ≥ K`
and every tree `τ` of order `K`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 9. -/
def Coordinated (μ : Measure PlantedTree) : Prop :=
  ∀ K H, 1 ≤ K → K ≤ H → ∀ τ ∈ orderSet K, completeSubtreeLaw μ H K τ = μ[|orderSet K] {τ}

/-- Horton self-similarity (Definition 10 of the source): a coordinated, Horton prune-invariant
probability measure.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 10. -/
def HortonSelfSimilar (μ : Measure PlantedTree) : Prop :=
  IsProbabilityMeasure μ ∧ Coordinated μ ∧ HortonPruneInvariant μ

/-- `N_k[K] = E_K[N_k]`, the mean number of branches of order `k` under `μ_K`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §3.3. -/
noncomputable def meanBranchCount (μ : Measure PlantedTree) (k K : ℕ) : ℝ≥0∞ :=
  ∫⁻ t, (branchCount t k : ℝ≥0∞) ∂μ[|orderSet K]

/-- `N_{i,j}[K] = E_K[N_{i,j}]`, the mean number of side branches with Tokunaga index
`{i, j}` under `μ_K`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §3.3. -/
noncomputable def meanSideBranchCount (μ : Measure PlantedTree) (i j K : ℕ) : ℝ≥0∞ :=
  ∫⁻ t, (sideBranchCount t i j : ℝ≥0∞) ∂μ[|orderSet K]

/-- The Tokunaga coefficient `T_{i,j}[K] = N_{i,j}[K] / N_j[K]` (equation (14) of the
source).

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §3.3, equation (14). -/
noncomputable def tokunagaCoeff (μ : Measure PlantedTree) (i j K : ℕ) : ℝ :=
  (meanSideBranchCount μ i j K).toReal / (meanBranchCount μ j K).toReal

/-- The setting of §3.3 of the source: `μ` is a probability measure on binary trees, each order
`K ≥ 1` has positive probability, and the means `N_j[K]` and `N_{i,j}[K]` are finite for
`1 ≤ i < j ≤ K`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §3.1, equation (6), and §3.3. The source does not state the clause that
each order K ≥ 1 has positive probability; its conditional measures μ_K of (6) are defined only
then. -/
def MeanSetting (μ : Measure PlantedTree) : Prop :=
  IsProbabilityMeasure μ ∧ μ {t | ¬ t.IsBinary} = 0 ∧ (∀ K, 1 ≤ K → μ (orderSet K) ≠ 0) ∧
    ∀ K i j, 1 ≤ i → i < j → j ≤ K →
      meanBranchCount μ j K ≠ ∞ ∧ meanSideBranchCount μ i j K ≠ ∞

/-- Mean coordination (Definition 12 of the source): `T_{i,j}[K]` does not depend on `K ≥ 2`
for `1 ≤ i < j ≤ K`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 12. -/
def MeanCoordinated (μ : Measure PlantedTree) : Prop :=
  ∃ T : ℕ → ℕ → ℝ, ∀ K i j, 2 ≤ K → 1 ≤ i → i < j → j ≤ K → tokunagaCoeff μ i j K = T i j

/-- The Toeplitz property (Definition 13 of the source): for every `K ≥ 2` there is a sequence
`T_k[K] ≥ 0` with `T_{i,j}[K] = T_{j-i}[K]` for `1 ≤ i < j ≤ K`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 13. -/
def Toeplitz (μ : Measure PlantedTree) : Prop :=
  ∀ K, 2 ≤ K → ∃ T : ℕ → ℝ, (∀ k, 0 ≤ T k) ∧
    ∀ i j, 1 ≤ i → i < j → j ≤ K → tokunagaCoeff μ i j K = T (j - i)

/-- Mean Horton prune-invariance (Definition 15 of the source):
`T_{i,j}[K] = T_{i+1,j+1}[K+1]` for `K ≥ 2` and `1 ≤ i < j ≤ K`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 15. -/
def MeanPruneInvariant (μ : Measure PlantedTree) : Prop :=
  ∀ K i j, 2 ≤ K → 1 ≤ i → i < j → j ≤ K →
    tokunagaCoeff μ i j K = tokunagaCoeff μ (i + 1) (j + 1) (K + 1)

/-- Mean Horton self-similarity by Definition 14 of the source: mean coordinated and Toeplitz,
in the setting of §3.3 (`MeanSetting`).

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 14. -/
def MeanHortonSelfSimilar (μ : Measure PlantedTree) : Prop :=
  MeanSetting μ ∧ MeanCoordinated μ ∧ Toeplitz μ

/-- Mean Horton self-similarity by Definition 16 of the source: mean coordinated and mean
Horton prune-invariant, in the setting of §3.3 (`MeanSetting`).

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 16. -/
def MeanHortonSelfSimilarByPruning (μ : Measure PlantedTree) : Prop :=
  MeanSetting μ ∧ MeanCoordinated μ ∧ MeanPruneInvariant μ

/-- Tokunaga self-similarity with parameters `(a, c)` (Definition 17 of the source): mean
Horton self-similar (Definition 14) with Tokunaga sequence `T_k = a c^{k-1}`, that is,
`T_{i,j}[K] = a c^{j-i-1}` for `K ≥ 2` and `1 ≤ i < j ≤ K`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 17. -/
def TokunagaSelfSimilarWith (μ : Measure PlantedTree) (a c : ℝ) : Prop :=
  MeanHortonSelfSimilar μ ∧
    ∀ K i j, 2 ≤ K → 1 ≤ i → i < j → j ≤ K → tokunagaCoeff μ i j K = a * c ^ (j - i - 1)

/-- Tokunaga self-similarity (Definition 17 of the source) with some parameters `a ≥ 0` and
`c > 0`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 17. -/
def TokunagaSelfSimilar (μ : Measure PlantedTree) : Prop :=
  ∃ a c : ℝ, 0 ≤ a ∧ 0 < c ∧ TokunagaSelfSimilarWith μ a c

/-- The strong Horton law for branch numbers with exponent `R` (Definition 18 of the source):
for every `k ≥ 1`, `N_k[T] / N_1[T] → R^{1-k}` in probability under `μ_K` as `K → ∞`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 18. -/
def StrongHortonLaw (μ : Measure PlantedTree) (R : ℝ) : Prop :=
  ∀ k, 1 ≤ k → ∀ ε > 0, Tendsto (fun K => μ[|orderSet K]
    {t | ε < |(branchCount t k : ℝ) / branchCount t 1 - (R ^ (k - 1))⁻¹|}) atTop (𝓝 0)

/-- The strong Horton law for mean branch numbers with exponent `R` (Definition 19 of the
source): for every `k ≥ 1`, `N_k[K] / N_1[K] → R^{1-k}` as `K → ∞`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Definition 19. -/
def StrongHortonLawMean (μ : Measure PlantedTree) (R : ℝ) : Prop :=
  ∀ k, 1 ≤ k → Tendsto (fun K => (meanBranchCount μ k K).toReal / (meanBranchCount μ 1 K).toReal)
    atTop (𝓝 (R ^ (k - 1))⁻¹)

/-! ### Galton–Watson trees -/

/-- The probability of the drawing `t` under the plane Galton–Watson law with offspring law
`ν`: the product, over the vertices, of `ν {k}` with `k` the number of children.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §2.8. J. Neveu, *Arbres et processus de Galton–Watson*, Ann. Inst. H.
Poincaré Probab. Statist. 22 (1986) 199–207. -/
noncomputable def gwWeight (ν : Measure ℕ) : OrderedTree → ℝ≥0∞
  | .node cs => ν {cs.length} * (cs.map (gwWeight ν)).prod

/-- The Galton–Watson law `𝒢𝒲({q_k})` with offspring law `ν` (`q_k = ν {k}`) on unordered
planted trees: the image, under forgetting the planar embedding and series reduction, of the
measure giving each drawing `t` the mass `gwWeight ν t`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §2.8, for ν {1} = 0. Series reduction, for 0 < ν {1} < 1, is introduced
here. -/
noncomputable def gwLaw (ν : Measure ℕ) : Measure PlantedTree :=
  (Measure.sum fun t : OrderedTree => gwWeight ν t • Measure.dirac t).map
    fun t => (PlantedTree.mk t).reduce

/-- **Horton self-similarity of Galton–Watson trees** (Kovchegov and Zaliapin, Theorem 4,
(a)–(d), after Burd, Waymire and Winn). Let `ν` be an offspring law with `q₁ = ν {1} = 0` and
mean `∑ k q_k ≤ 1`, the conditions under which the source's §2.8 takes `𝒢𝒲({q_k})` as a measure
on the space `𝒯^|` of finite reduced planted trees. The following are equivalent: the law is
Horton self-similar (Definition 10); it is mean Horton self-similar by Definition 14; it is mean
Horton self-similar by Definition 16; it is Tokunaga self-similar (Definition 17);
`q₀ = q₂ = 1/2`. Mean and
Tokunaga self-similarity are defined for measures on binary trees, so they include that the law
is concentrated on binary trees, that every order has positive probability and that the means
`N_j[K]`, `N_{i,j}[K]` are finite.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Theorem 4, (a)–(d). G. A. Burd, E. C. Waymire and R. D. Winn, *A
self-similar invariance of critical binary Galton–Watson trees*, Bernoulli 6 (2000) 1–21. -/
theorem_wanted galtonWatson_hortonSelfSimilar_tfae (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h₁ : ν {1} = 0) (hmean : mean ν ≤ 1) :
    [HortonSelfSimilar (gwLaw ν), MeanHortonSelfSimilar (gwLaw ν),
      MeanHortonSelfSimilarByPruning (gwLaw ν), TokunagaSelfSimilar (gwLaw ν),
      ν {0} = 1 / 2 ∧ ν {2} = 1 / 2].TFAE

/-- **Tokunaga sequence and Horton exponent of the critical binary Galton–Watson tree**
(Kovchegov and Zaliapin, Theorem 4, last sentence). The critical binary law `𝒢𝒲(1/2, 1/2)`
(offspring law with mass `1/2` at `0` and at `2`) is Tokunaga self-similar with
`(a, c) = (1, 2)`, so its Tokunaga sequence is `T_k = 2^{k-1}`, and it satisfies the strong
Horton law with exponent `R = 4` in both versions of §4 of the source: for branch numbers in
probability (Definition 18; see also Corollary 6 and Example 12) and for mean branch numbers
(Definition 19; see also Theorem 1).

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Theorem 4 (last sentence), Theorem 1, Corollary 6 and Example 12. G. A.
Burd, E. C. Waymire and R. D. Winn, *A self-similar invariance of critical binary Galton–Watson
trees*, Bernoulli 6 (2000) 1–21. -/
theorem_wanted criticalBinaryGaltonWatson_tokunaga_strongHorton :
    TokunagaSelfSimilarWith (gwLaw (binaryOffspring (1 / 2))) 1 2 ∧
      StrongHortonLaw (gwLaw (binaryOffspring (1 / 2))) 4 ∧
      StrongHortonLawMean (gwLaw (binaryOffspring (1 / 2))) 4

open scoped Classical in
/-- The probability that a branch of order `j`, chosen uniformly among the branches of order `j`
of a tree drawn from `μ` conditioned to have one (to have order at least `j`), has its list of
side-branch orders in `E`.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Proposition 6 (a branch of order j chosen uniformly). Recording the
side-branch orders as a list along the branch is introduced here. -/
noncomputable def uniformBranchProb (μ : Measure PlantedTree) (j : ℕ) (E : Set (List ℕ)) :
    ℝ≥0∞ :=
  (∫⁻ t, (((branches t).filter fun b => b.order = j ∧ b.sides ∈ E).card : ℝ≥0∞) /
      branchCount t j ∂μ) / μ {t | 0 < branchCount t j}

/-- **Branch structure of the critical binary Galton–Watson tree** (Kovchegov and Zaliapin,
Proposition 6, after Burd, Waymire and Winn). Let `T ∼ 𝒢𝒲(1/2, 1/2)`.
* Its order is `Geom₁(1/2)`: `P(ord T = K) = 2^{-K}` for `K ≥ 1`.
* For `j ≥ 2`, let `b_j` be a branch of order `j` chosen uniformly among those of `T` (given
  `ord T ≥ j`), and `m_j` its number of side branches. Then `m_j ∼ Geom₀(p)` with `p = 2^{1-j}`:
  `P(m_j = m) = p (1 - p)^m`; its mean is `2^{j-1} - 1 = T₁ + ⋯ + T_{j-1}`, with `T_k = 2^{k-1}`
  the Tokunaga coefficients; and given `m_j`, the side branches have independent orders, each
  equal to `i ∈ {1, …, j-1}` with probability `T_{j-i} / (T₁ + ⋯ + T_{j-1})`. The last claim is
  stated as the probability of each list of side-branch orders, read from the initial vertex of
  `b_j` upwards.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Proposition 6. G. A. Burd, E. C. Waymire and R. D. Winn, *A self-similar
invariance of critical binary Galton–Watson trees*, Bernoulli 6 (2000) 1–21. The source states that,
given m_j, the side branches have independent orders; reading them as a list along the branch, from
its initial vertex, is this statement's. -/
theorem_wanted criticalBinaryGaltonWatson_branchStructure :
    (∀ K, 1 ≤ K → gwLaw (binaryOffspring (1 / 2)) (orderSet K) = (1 / 2) ^ K) ∧
      ∀ j, 2 ≤ j →
        (∀ m : ℕ, uniformBranchProb (gwLaw (binaryOffspring (1 / 2))) j {l | l.length = m} =
          ENNReal.ofReal (((2 : ℝ) ^ (j - 1))⁻¹ * (1 - ((2 : ℝ) ^ (j - 1))⁻¹) ^ m)) ∧
        (∑' m : ℕ, (m : ℝ≥0∞) *
            uniformBranchProb (gwLaw (binaryOffspring (1 / 2))) j {l | l.length = m} =
          ENNReal.ofReal ((2 : ℝ) ^ (j - 1) - 1)) ∧
        (2 : ℝ) ^ (j - 1) - 1 = ∑ k ∈ Finset.Icc 1 (j - 1), (2 : ℝ) ^ (k - 1) ∧
        ∀ l : List ℕ, uniformBranchProb (gwLaw (binaryOffspring (1 / 2))) j {l} =
          if ∀ i ∈ l, 1 ≤ i ∧ i < j then
            ENNReal.ofReal (((2 : ℝ) ^ (j - 1))⁻¹ * (1 - ((2 : ℝ) ^ (j - 1))⁻¹) ^ l.length *
              (l.map fun i => (2 : ℝ) ^ (j - i - 1) /
                ∑ k ∈ Finset.Icc 1 (j - 1), (2 : ℝ) ^ (k - 1)).prod)
          else 0

/-- **Attraction property of the critical binary Galton–Watson tree** (Kovchegov and
Zaliapin, Theorem 5, after Burd, Waymire and Winn). Let `ν` be a critical offspring law
(`q₁ ≠ 1` and `∑ k q_k = 1`) with bounded offspring number (`q_j = 0` for all `j ≥ j₀`, for some
`j₀ ≥ 2`), and `T ∼ 𝒢𝒲({q_k})`. Then for every nonempty tree `τ`,
`P(ℛⁿ(T) = τ | ℛⁿ(T) ≠ φ) → μ*(τ)` as `n → ∞`, where `μ* = 𝒢𝒲(1/2, 1/2)`, which vanishes off
the binary trees. For `0 < q₁ < 1` the tree is series-reduced first (see `gwLaw`).

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Theorem 5. G. A. Burd, E. C. Waymire and R. D. Winn, *A self-similar
invariance of critical binary Galton–Watson trees*, Bernoulli 6 (2000) 1–21. The source does not
treat 0 < q₁ < 1 separately; for it this statement concerns the series-reduced tree. -/
theorem_wanted galtonWatson_prune_attraction (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h₁ : ν {1} ≠ 1) (hcrit : mean ν = 1) (hbdd : ∃ j₀, 2 ≤ j₀ ∧ ∀ j, j₀ ≤ j → ν {j} = 0)
    (τ : PlantedTree) :
    Tendsto (fun n => gwLaw ν {t | pruneOpt^[n] (some t) = some τ} /
        gwLaw ν {t | pruneOpt^[n] (some t) ≠ none})
      atTop (𝓝 (gwLaw (binaryOffspring (1 / 2)) {τ}))

/-! ### Uniform plane binary trees -/

open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)

/-- `N_j[T]` for a plane binary tree `T`: the number of branches of order `j` of its shape.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §5.1.3 (the branch counts N_j^{(N)}[T]). -/
noncomputable def planeBranchCount (t : PlaneTree Unit) (j : ℕ) : ℕ :=
  MathlibExt.Combinatorics.Horton.branchCount (some (MathlibExt.Combinatorics.Horton.shape t)) j

/-- The probability of the event `E` for a tree drawn uniformly from the plane (ordered) binary
trees with `N` leaves.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, §5.1.3 (T uniform on the plane binary trees with N leaves). -/
noncomputable def uniformPlaneProb (N : ℕ) (E : Set (PlaneTree Unit)) : ℝ :=
  ({t : PlaneTree Unit | t.leaves.card = N} ∩ E).ncard /
    {t : PlaneTree Unit | t.leaves.card = N}.ncard

/-- **Horton laws for uniform plane binary trees** (Kovchegov and Zaliapin, Corollary 2,
equation (65) and Theorem 8, after Wang and Waymire). Let `T` be uniform on the plane binary
trees with `N` leaves and `N_j` its number of branches of order `j`. As `N → ∞`:
`N_j / N → 4^{-(j-1)}` in probability for every `j ≥ 1`; `N_{j+1} / N_j → 1/4` in probability for
every `j ≥ 1` (with `0/0 = 0`); and `√N (N_2 / N - 1/4)` converges in distribution to the centred
normal law with variance `4^{-2}`, stated through the distribution functions, as the limit law
is continuous.

Source: Y. Kovchegov and I. Zaliapin, *Random self-similar trees: A mathematical theory of Horton
laws*, arXiv:1905.02629v2, Corollary 2, equation (65) and Theorem 8. S. X. Wang and E. C. Waymire,
*A large deviation rate and central limit theorem for Horton ratios*, SIAM J. Discrete Math. 4
(1991) 575–588, Theorems 2.1 and 2.4. -/
theorem_wanted uniformPlaneBinaryTree_hortonLaws :
    (∀ j, 1 ≤ j → ∀ ε > 0, Tendsto (fun N : ℕ => uniformPlaneProb N
      {t | ε < |(planeBranchCount t j : ℝ) / N - ((4 : ℝ) ^ (j - 1))⁻¹|}) atTop (𝓝 0)) ∧
      (∀ j, 1 ≤ j → ∀ ε > 0, Tendsto (fun N : ℕ => uniformPlaneProb N
        {t | ε < |(planeBranchCount t (j + 1) : ℝ) / planeBranchCount t j - 1 / 4|})
        atTop (𝓝 0)) ∧
      ∀ x : ℝ, Tendsto (fun N : ℕ => uniformPlaneProb N
        {t | Real.sqrt N * ((planeBranchCount t 2 : ℝ) / N - 1 / 4) ≤ x})
        atTop (𝓝 (cdf (gaussianReal 0 (1 / 16)) x))

end WantedExt.Biology.CriticalBinaryGaltonWatsonHortonWanted
