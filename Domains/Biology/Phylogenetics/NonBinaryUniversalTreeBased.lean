/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Set.Function
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs

/-!
# Universal tree-based networks

We use topological coordinates, not a planar ordering: number the internal vertices of a rooted
phylogenetic tree in any topological order, then number its leaves in taxon order. To give an
unrooted tree on two or more taxa, cut off taxon zero and root at its former neighbor; conversely,
restore the pendant edge and forget the orientation. Cutting a two-taxon edge leaves a singleton.

Here is an alternative construction for the existence result of Fischer, Galla and Wicke. Put a
row of possible branching vertices in topological order. Each may send an arc to the input port of
any later branching vertex or any leaf. A port separates multiple parents from multiple children;
the first branching vertex after the root needs no port. A target with fewer branches uses the
spare vertices in series on the edge leading to taxon zero. Thus its subdivision covers *every*
vertex, not merely the vertices needed to display the tree.

The source is M. Fischer, M. Galla and K. Wicke, *Non-binary universal tree-based networks*,
<https://arxiv.org/abs/2001.06093>, §1, Theorem 1 and Corollary 1.
-/

@[expose] public section

namespace Phylogenetics.UniversalNetwork

/-- A finite graph in vertex coordinates `0, …, size - 1`, with one named vertex for each taxon
in `Fin n`. `arc` is directed adjacency; symmetric adjacency describes an undirected graph.
Validity conditions on adjacency and the labels are imposed by the network predicates.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
arXiv:2001.06093. -/
structure Diagram (n : ℕ) where
  /-- The number of vertices, including taxa, in the diagram on `Fin n`.
  Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
  arXiv:2001.06093. -/
  size : ℕ
  /-- Adjacency in vertex coordinates; the network predicates impose degree and range conditions.
  Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
  arXiv:2001.06093. -/
  arc : ℕ → ℕ → Prop
  /-- The vertex carrying each taxon label in `Fin n`.
  Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
  arXiv:2001.06093. -/
  label : Fin n → ℕ

/-- A rooted phylogenetic tree on `Fin n`, in topological order on its `forks` internal vertices
followed by its leaves in label order. Each vertex `i + 1` has one earlier internal parent, and
each internal vertex has at least two distinct children. Vertex zero is the root. In particular
the isolated labelled root is allowed when `n = 1`. The children have no specified planar order.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
arXiv:2001.06093. -/
structure Tree (n : ℕ) where
  /-- The number of internal branching vertices of this rooted tree, before the `n` leaves.
  Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
  arXiv:2001.06093. -/
  forks : ℕ
  /-- The tree contains at least one vertex, including in the singleton case.
  Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
  arXiv:2001.06093. -/
  nonempty : 0 < forks + n
  /-- The unique internal parent of each non-root vertex, indexed by its vertex number minus one.
  Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
  arXiv:2001.06093. -/
  parent : Fin (forks + n - 1) → Fin forks
  /-- For each non-root vertex the parent precedes it in the topological numbering.
  Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
  arXiv:2001.06093. -/
  earlier : ∀ i, (parent i).val < i.val + 1
  /-- Every internal vertex has at least two distinct children.
  Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
  arXiv:2001.06093. -/
  branching : ∀ p, ∃ i j, i ≠ j ∧ parent i = p ∧ parent j = p

/-- The graph of a rooted tree in parent coordinates: the arc into `i + 1` starts at its parent,
and taxon `x` is vertex `forks + x`.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
arXiv:2001.06093. -/
def Tree.diagram {n : ℕ} (T : Tree n) : Diagram n where
  size := T.forks + n
  arc u v := ∃ i, (T.parent i).val = u ∧ i.val + 1 = v
  label x := T.forks + x.val

private def single : Diagram 1 := ⟨1, fun _ _ => False, fun _ => 0⟩

/-- Adjoin taxon zero above vertex zero and forget arc directions, retaining all other vertices
and incrementing their indices and taxon labels. Applied to a rooted network, this attaches the
outgroup leaf at the former root; applied to an isolated vertex it gives a single edge.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1 and Corollary 1,
arXiv:2001.06093; the outgroup presentation is used here. -/
def Diagram.withOutgroup {n : ℕ} (D : Diagram n) : Diagram (n + 1) where
  size := D.size + 1
  arc
    | 0, 0 => False
    | 0, v + 1 => v = 0
    | u + 1, 0 => u = 0
    | u + 1, v + 1 => D.arc u v ∨ D.arc v u
  label := Fin.cases 0 fun x => D.label x + 1

/-- Unrooted phylogenetic trees on `Fin n`, presented by cutting off the outgroup leaf (taxon
zero). There is the isolated labelled vertex on one taxon; on `m + 2` taxa the remaining tree is
a rooted phylogenetic tree on `m + 1` taxa. This presentation roots at the unique neighbor of the
removed leaf, whose remaining degree is at least two unless the original tree was a single edge.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1 and Corollary 1,
arXiv:2001.06093. -/
inductive UnrootedTree : ℕ → Type where
  /-- The single isolated vertex, labelled by the only taxon.
  Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
  arXiv:2001.06093. -/
  | singleton : UnrootedTree 1
  /-- An unrooted tree on `m + 2` taxa specified by its rooted remainder after removing taxon zero.
  Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
  arXiv:2001.06093. -/
  | outgroup {m : ℕ} (tree : Tree (m + 1)) : UnrootedTree (m + 2)

/-- The undirected diagram of an unrooted phylogenetic tree, restoring the outgroup edge or,
for the singleton tree, taking the isolated labelled vertex.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
arXiv:2001.06093. -/
def UnrootedTree.diagram {n : ℕ} : UnrootedTree n → Diagram n
  | .singleton => ⟨1, fun _ _ => False, fun _ => 0⟩
  | .outgroup T => T.diagram.withOutgroup

private def two (P : ℕ → Prop) : Prop := ∃ a b, a ≠ b ∧ P a ∧ P b

open Classical in
/-- A rooted network has a nonempty finite vertex interval with all arcs directed forward, and
injectively labelled leaves in that interval. The root has at least two children; every other
vertex is either a labelled leaf (one parent, no children), a tree vertex (one parent, at least
two children), or a reticulation (at least two parents, one child). The only exception is the
isolated labelled root on one taxon. The forward ordering excludes cycles, and the parent
condition forces reachability from zero. The adjacency relation disallows parallel arcs.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
arXiv:2001.06093. -/
def IsRootedNetwork {n : ℕ} (D : Diagram n) : Prop :=
  let two (P : ℕ → Prop) := ∃ a b, a ≠ b ∧ P a ∧ P b
  0 < D.size ∧ (∀ u v, D.arc u v → u < v ∧ v < D.size) ∧ Function.Injective D.label ∧
  (∀ x, D.label x < D.size) ∧ ((D.size = 1 ∧ n = 1) ∨
    (two (D.arc 0) ∧ (∀ x, D.label x ≠ 0) ∧ ∀ v, 0 < v → v < D.size →
      if v ∈ Set.range D.label then (∃! u, D.arc u v) ∧ (∀ w, ¬ D.arc v w)
      else ((∃! u, D.arc u v) ∧ two (D.arc v)) ∨ (two (D.arc · v) ∧ ∃! w, D.arc v w)))

open Classical in
/-- An unrooted network has bounded, loopless, symmetric adjacency and every vertex is reachable
from vertex zero. The labels are injective and in range. A labelled vertex has degree one and
an unlabelled vertex has at least three neighbors, except that the one-vertex graph on one taxon
is allowed. Degrees are not required to be binary.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
arXiv:2001.06093. -/
def IsUnrootedNetwork {n : ℕ} (D : Diagram n) : Prop :=
  let three (P : ℕ → Prop) := ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P a ∧ P b ∧ P c
  0 < D.size ∧ (∀ u v, D.arc u v → u < D.size ∧ v < D.size ∧ u ≠ v) ∧
  (∀ u v, D.arc u v → D.arc v u) ∧ (∀ v, v < D.size → Relation.ReflTransGen D.arc 0 v) ∧
  Function.Injective D.label ∧ (∀ x, D.label x < D.size) ∧ ((D.size = 1 ∧ n = 1) ∨
    ∀ v, v < D.size → if v ∈ Set.range D.label then ∃! u, D.arc v u else three (D.arc v))

/-- For tree and network diagrams with the same taxa, `s` lists network vertices and `e` marks
the last vertex of each incoming edge path. The endpoints increase strictly from zero to the
last network position, labels agree, and all entering and consecutive edges of each path occur
in the network. This checks the paths only: `HasSpanningSubdivision` also checks that `T` is
a valid tree presentation and `s` is bijective.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1 (spanning
subdivisions), arXiv:2001.06093; the block coordinates are used here. -/
def SubdivisionBlocks {n : ℕ} (T N : Diagram n) (s e : ℕ → ℕ) : Prop :=
  StrictMono e ∧ e 0 = 0 ∧ e (T.size - 1) + 1 = N.size ∧
  (∀ x, s (e (T.label x)) = N.label x) ∧
  ∀ p i, p < i + 1 → T.arc p (i + 1) →
    N.arc (s (e p)) (s (e i + 1)) ∧ ∀ j, e i < j → j < e (i + 1) → N.arc (s j) (s (j + 1))

/-- A tree presentation in which vertex zero is the root of the numbering: every other vertex
has exactly one adjacent earlier parent. Arcs are loopless and in range, and either all forward
or symmetric. The labels are distinct and lie in the nonempty vertex interval. For symmetric
trees this is a condition on the numbering, not on planar order.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
arXiv:2001.06093; the parent-before-child coordinates are used here. -/
def Diagram.IsTreePresentation {n : ℕ} (T : Diagram n) : Prop :=
  (∀ i, i + 1 < T.size → ∃! p, p < i + 1 ∧ T.arc p (i + 1)) ∧ 0 < T.size ∧
  (∀ u v, T.arc u v → u < T.size ∧ v < T.size ∧ u ≠ v) ∧
  ((∀ u v, T.arc u v → u < v) ∨ Std.Symm T.arc) ∧
  Function.Injective T.label ∧ (∀ x, T.label x < T.size)

/-- A spanning, label-preserving subdivision of the tree diagram `T` in `N`. The source is a
tree presentation with exactly one earlier parent per non-root vertex. A source with reverse
arcs requires symmetric adjacency in the host. Number the support vertices by a permutation `s`
of the vertex interval. The endpoints `e` increase from zero to the last vertex. Each parent
edge `p → i + 1` enters its child's block `(e i, e (i+1)]` from the image of `p`, then traverses
consecutive vertices of that block. Different tree edges have different child blocks, so their
paths share neither an internal vertex nor an edge. The blocks exhaust all non-root vertices.
When `T` is a phylogenetic tree on these taxa, deleting unused edges gives a support tree whose
base tree is `T`.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
arXiv:2001.06093. -/
def HasSpanningSubdivision {n : ℕ} (T N : Diagram n) : Prop :=
  T.IsTreePresentation ∧ ((∀ u v, T.arc u v → u < v) ∨ Std.Symm N.arc) ∧
  ∃ s e : ℕ → ℕ, Set.BijOn s (Set.Iio N.size) (Set.Iio N.size) ∧ SubdivisionBlocks T N s e

/-- A rooted network on `Fin n` is universal tree-based if at least one rooted phylogenetic tree
is its base tree and every rooted phylogenetic tree on these labels is its base tree.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
arXiv:2001.06093. -/
def RootedUniversal {n : ℕ} (N : Diagram n) : Prop :=
  IsRootedNetwork N ∧ (∃ T : Tree n, HasSpanningSubdivision T.diagram N) ∧
    ∀ T : Tree n, HasSpanningSubdivision T.diagram N

/-- An unrooted network on `Fin n` is universal tree-based if it has a base tree and every
unrooted phylogenetic tree with these same labels is a base tree, including the isolated leaf
when `n = 1`.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
arXiv:2001.06093. -/
def UnrootedUniversal {n : ℕ} (N : Diagram n) : Prop :=
  IsUnrootedNetwork N ∧ (∃ T : UnrootedTree n, HasSpanningSubdivision T.diagram N) ∧
    ∀ T : UnrootedTree n, HasSpanningSubdivision T.diagram N

private theorem forks_bound {n : ℕ} (T : Tree n) : T.forks + 1 ≤ n := by
  classical
  choose a b hab ha hb using T.branching
  let f : Fin T.forks × Bool → Fin (T.forks + n - 1) := fun (p, c) => if c then a p else b p
  have hp (p : Fin T.forks) (c : Bool) : T.parent (f (p, c)) = p := by cases c <;> simp [f, ha, hb]
  have hinj : Function.Injective f := by
    rintro ⟨p, c⟩ ⟨q, d⟩ h
    have he : p = q := (hp p c).symm.trans ((congrArg T.parent h).trans (hp q d))
    subst q
    cases c <;> cases d <;> simp_all [f, Ne.symm]
  have h := Fintype.card_le_of_injective f hinj
  simp at h
  have := T.nonempty
  omega

private theorem pos_forks {n : ℕ} (T : Tree n) (hn : 2 ≤ n) : 0 < T.forks := by
  have h := (T.parent ⟨0, by omega⟩).isLt
  omega

private def singletonTree : Tree 1 where
  forks := 0
  nonempty := by decide
  parent := Fin.elim0
  earlier i := i.elim0
  branching i := i.elim0

private def star (n : ℕ) (hn : 2 ≤ n) : Tree n where
  forks := 1
  nonempty := by omega
  parent := fun _ => 0
  earlier i := by simp
  branching p := by
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, Subsingleton.elim .., Subsingleton.elim ..⟩
    intro h
    have := congrArg Fin.val h
    contradiction

private theorem single_rooted : IsRootedNetwork single := by
  exact ⟨by decide, fun _ _ => False.elim, fun _ _ _ => Subsingleton.elim ..,
    fun _ => Nat.zero_lt_one, Or.inl ⟨rfl, rfl⟩⟩

private theorem single_unrooted : IsUnrootedNetwork single := by
  refine ⟨by decide, fun _ _ => False.elim, fun _ _ => False.elim, ?_,
    fun _ _ _ => Subsingleton.elim .., fun _ => Nat.zero_lt_one, Or.inl ⟨rfl, rfl⟩⟩
  intro v hv
  change v < 1 at hv
  obtain rfl : v = 0 := by omega
  exact .refl

private theorem single_blocks (T : Tree 1) : SubdivisionBlocks T.diagram single id id := by
  have hk := forks_bound T
  have hz : T.forks = 0 := by omega
  refine ⟨strictMono_id, rfl, by simp [Tree.diagram, single, hz], ?_, ?_⟩
  · intro x
    simp [Tree.diagram, single, hz]
  · rintro p i _ ⟨j, _, _⟩
    have := (T.parent j).isLt
    omega

-- Vertex 0 is the root. Odd vertices below 2n branch; later odd vertices are labelled leaves.
-- Even positive vertices are input ports. Vertex 1 has only one possible parent and needs no port.
private def row (n : ℕ) : Diagram n where
  size := 4 * n
  label x := 2 * n + 2 * x.val + 1
  arc u v := u < v ∧ v < 4 * n ∧
    ((v % 2 = 1 ∧ u + 1 = v) ∨ (v % 2 = 0 ∧ (u = 0 ∨ u % 2 = 1) ∧ u < 2 * n))

private theorem row_rooted (n : ℕ) (hn : 2 ≤ n) : IsRootedNetwork (row n) := by
  have splitAt (u : ℕ) (hu : u = 0 ∨ u % 2 = 1) (hul : u < 2 * n) : two ((row n).arc u) := by
    refine ⟨2 * n, 2 * n + 2, by omega, ?_, ?_⟩ <;> dsimp [row] <;> omega
  have oneIn (v : ℕ) (hv : v < 4 * n) (ho : v % 2 = 1) : ∃! u, (row n).arc u v := by
    refine ⟨v - 1, ?_, ?_⟩
    · dsimp [row]; omega
    · intro u h; dsimp [row] at h; omega
  refine ⟨by dsimp [row]; omega, fun _ _ h => ⟨h.1, h.2.1⟩, ?_, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
  · intro a b h; apply Fin.ext; dsimp [row] at h; omega
  · intro a; have := a.isLt; dsimp [row]; omega
  · exact splitAt 0 (Or.inl rfl) (by omega)
  · intro x; dsimp [row]; omega
  · intro v hv hlim
    change v < 4 * n at hlim
    split
    · rename_i h
      obtain ⟨x, rfl⟩ := h
      refine ⟨oneIn _ hlim (by dsimp [row]; omega), ?_⟩
      intro w h; dsimp [row] at h; omega
    · rename_i h
      by_cases ho : v % 2 = 1
      · have hl : v < 2 * n := by
          by_contra! hle
          apply h
          exact ⟨⟨(v - 2 * n) / 2, by omega⟩, by dsimp [row]; omega⟩
        exact Or.inl ⟨oneIn v hlim ho, splitAt v (Or.inr ho) hl⟩
      · right
        refine ⟨⟨0, 1, by decide, ?_, ?_⟩, ⟨v + 1, ?_, ?_⟩⟩
        · dsimp [row]; omega
        · dsimp [row]; omega
        · dsimp [row]; omega
        · intro w hw; dsimp [row] at hw; omega

-- The incoming block for the first leaf (i = k) absorbs every unused branch slot in the row.
private def lastVertex (n k i : ℕ) : ℕ :=
  if i = 0 then 0 else if i < k then 2 * i - 1 else 2 * n + 2 * (i - k) + 1

private theorem row_blocks {n : ℕ} (hn : 2 ≤ n) (T : Tree n) :
    SubdivisionBlocks T.diagram (row n) id (lastVertex n T.forks) := by
  have hk := forks_bound T
  have hk0 := pos_forks T hn
  refine ⟨strictMono_nat_of_lt_succ (fun i => ?_), by simp [lastVertex], ?_, ?_, ?_⟩
  · change lastVertex n T.forks i < lastVertex n T.forks (i + 1)
    by_cases h0 : i = 0 <;> by_cases h1 : i < T.forks <;> by_cases h2 : i + 1 < T.forks <;>
      simp only [lastVertex, h0, h1, h2, Nat.add_one_ne_zero, ite_true, ite_false] <;>
      first | omega | split <;> omega
  · dsimp [Tree.diagram, row, lastVertex]; split_ifs <;> omega
  · intro x; dsimp [Tree.diagram, row, lastVertex]; split_ifs <;> omega
  · rintro p i h ⟨c, hp, hc⟩
    have hp' := (T.parent c).isLt
    have hc' := c.isLt
    have he := T.earlier c
    have hpi : p < T.forks := by omega
    change (row n).arc (lastVertex n T.forks p) (lastVertex n T.forks i + 1) ∧ _
    constructor
    · dsimp [row, lastVertex]; split_ifs <;> omega
    · intro j hj hj'
      dsimp [id, row, lastVertex] at *
      split_ifs at hj hj' <;> omega

private theorem lift_blocks {n : ℕ} {T N : Diagram n} {e : ℕ → ℕ}
    (h : SubdivisionBlocks T N id e) (forward : ∀ u v, T.arc u v → u < v) (hT : 0 < T.size) :
    SubdivisionBlocks T.withOutgroup N.withOutgroup id
      (fun i => Nat.casesOn i 0 fun j => e j + 1) := by
  obtain ⟨hs, hz, hend, hleaf, hpath⟩ := h
  refine ⟨strictMono_nat_of_lt_succ ?_, rfl, ?_, ?_, ?_⟩
  · intro i; cases i with
    | zero => simp
    | succ i => exact Nat.succ_lt_succ (hs (Nat.lt_succ_self i))
  · change Nat.casesOn (T.size + 1 - 1) 0 (fun j => e j + 1) + 1 = N.size + 1
    rw [Nat.add_sub_cancel, show T.size = (T.size - 1) + 1 by omega]
    simpa using congrArg Nat.succ hend
  · intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rfl
    · change e (T.label i) + 1 = N.label i + 1
      exact congrArg Nat.succ (hleaf i)
  · intro p i hp ha
    cases i with
    | zero =>
      obtain rfl : p = 0 := by omega
      refine ⟨rfl, ?_⟩
      intro j hj hj'
      change j < e 0 + 1 at hj'
      change 0 < j at hj
      omega
    | succ i =>
      cases p with
      | zero => exact False.elim (Nat.succ_ne_zero _ ha)
      | succ p =>
        change T.arc p (i + 1) ∨ T.arc (i + 1) p at ha
        have hl : p < i + 1 := by omega
        have ht := ha.resolve_right (fun hr => (Nat.lt_asymm hl) (forward _ _ hr))
        obtain ⟨hfirst, hrest⟩ := hpath p i hl ht
        refine ⟨Or.inl hfirst, ?_⟩
        intro j hj hj'
        cases j with
        | zero => simp at hj
        | succ j =>
          exact Or.inl (hrest j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hj'))

private theorem outgroup_network {n : ℕ} {D : Diagram n} (h : IsRootedNetwork D) (hn : 0 < n) :
    IsUnrootedNetwork D.withOutgroup := by
  classical
  obtain ⟨hsize, hf, hi, hl, hcases⟩ := h
  have hlab (v : ℕ) : v + 1 ∈ Set.range D.withOutgroup.label ↔ v ∈ Set.range D.label := by
    constructor
    · rintro ⟨x, hx⟩
      refine Fin.cases (motive := fun i => D.withOutgroup.label i = v + 1 → _) ?_
        (fun j h => ⟨j, Nat.succ.inj h⟩) x hx
      simp [Diagram.withOutgroup]
    · rintro ⟨x, rfl⟩; exact ⟨x.succ, rfl⟩
  have parent (v : ℕ) (hv : 0 < v) (hm : v < D.size) : ∃ u, D.arc u v := by
    rcases hcases with ⟨hs, _⟩ | ⟨_, _, hd⟩
    · omega
    · specialize hd v hv hm
      split at hd
      · exact hd.1.exists
      · rcases hd with h | h
        · exact h.1.exists
        · obtain ⟨a, _, _, ha, _⟩ := h.1; exact ⟨a, ha⟩
  have reach (v : ℕ) (hv : v < D.size) : Relation.ReflTransGen D.withOutgroup.arc 0 (v + 1) := by
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      by_cases hzero : v = 0
      · subst v; exact .single rfl
      · obtain ⟨u, hu⟩ := parent v (by omega) hv
        have hlt := (hf _ _ hu).1
        exact (ih u hlt (by omega)).tail (Or.inl hu)
  refine ⟨by dsimp [Diagram.withOutgroup]; omega, ?_, ?_, ?_, ?_, ?_, Or.inr ?_⟩
  · intro u v ha
    cases u <;> cases v <;> simp only [Diagram.withOutgroup] at ha ⊢
    · subst_vars; omega
    · subst_vars; omega
    · rcases ha with ha | ha <;> obtain ⟨_, _⟩ := hf _ _ ha <;> omega
  · intro u v ha; cases u <;> cases v <;> first | exact ha | exact Or.symm ha
  · intro v hv; cases v with
    | zero => exact .refl
    | succ v => exact reach v (Nat.lt_of_succ_lt_succ hv)
  · intro x y hxy
    revert hxy
    refine Fin.cases ?_ (fun i => ?_) x <;> refine Fin.cases ?_ (fun j => ?_) y
    · exact fun _ => rfl
    · simp [Diagram.withOutgroup]
    · simp [Diagram.withOutgroup]
    · exact fun he => congrArg Fin.succ (hi (Nat.succ.inj he))
  · intro x
    exact Fin.cases (by change 0 < D.size + 1; omega)
      (fun i => Nat.succ_lt_succ (hl i)) x
  · intro v hv
    cases v with
    | zero =>
      rw [ite_eq_left (show 0 ∈ Set.range D.withOutgroup.label from ⟨0, rfl⟩)]
      refine ⟨1, rfl, ?_⟩
      intro w hw; cases w with
      | zero => contradiction
      | succ w => exact congrArg Nat.succ hw
    | succ v =>
      have hm : v < D.size := Nat.lt_of_succ_lt_succ hv
      rcases hcases with ⟨hs, _⟩ | ⟨hsplit, hnonzero, hd⟩
      · obtain rfl : v = 0 := by omega
        have hl0 := hl ⟨0, hn⟩
        rw [ite_eq_left ((hlab 0).2 ⟨⟨0, hn⟩, by omega⟩)]
        refine ⟨0, rfl, ?_⟩
        intro w hw; cases w with
        | zero => rfl
        | succ w => rcases hw with hw | hw <;> obtain ⟨_, _⟩ := hf _ _ hw <;> omega
      · by_cases hv0 : v = 0
        · subst v
          rw [ite_eq_right (fun h => by obtain ⟨x, hx⟩ := (hlab 0).1 h; exact hnonzero x hx)]
          obtain ⟨a, b, hab, ha, hb⟩ := hsplit
          exact ⟨0, a + 1, b + 1, by omega, by omega, by omega, rfl, Or.inl ha, Or.inl hb⟩
        · specialize hd v (by omega) hm
          by_cases hlabel : v ∈ Set.range D.label
          · rw [ite_eq_left ((hlab v).2 hlabel)]
            rw [ite_eq_left hlabel] at hd
            obtain ⟨⟨p, hp, hu⟩, hsink⟩ := hd
            refine ⟨p + 1, Or.inr hp, ?_⟩
            intro w hw; cases w with
            | zero => exact (hv0 hw).elim
            | succ w => exact congrArg Nat.succ (hu w (hw.resolve_left (hsink w)))
          · rw [ite_eq_right (fun h => hlabel ((hlab v).1 h))]
            rw [ite_eq_right hlabel] at hd
            rcases hd with ⟨⟨p, hp, _⟩, a, b, hab, ha, hb⟩ | ⟨⟨a, b, hab, ha, hb⟩, c, hc, _⟩
            · have := (hf _ _ hp).1; have := (hf _ _ ha).1; have := (hf _ _ hb).1
              exact ⟨p + 1, a + 1, b + 1, by omega, by omega, by omega,
                Or.inr hp, Or.inl ha, Or.inl hb⟩
            · have := (hf _ _ ha).1; have := (hf _ _ hb).1; have := (hf _ _ hc).1
              exact ⟨a + 1, b + 1, c + 1, by omega, by omega, by omega,
                Or.inr ha, Or.inr hb, Or.inl hc⟩

private def canopy : (n : ℕ) → Diagram n
  | 0 => row 0
  | 1 => single
  | n + 2 => row (n + 2)

private theorem canopy_network {n : ℕ} (hn : 0 < n) : IsRootedNetwork (canopy n) := by
  cases n with
  | zero => omega
  | succ m => cases m with
    | zero => exact single_rooted
    | succ j => exact row_rooted _ (by omega)

private theorem canopy_blocks {n : ℕ} (T : Tree n) :
    ∃ e, SubdivisionBlocks T.diagram (canopy n) id e := by
  cases n with
  | zero => have := forks_bound T; omega
  | succ m => cases m with
    | zero => exact ⟨id, single_blocks T⟩
    | succ j => exact ⟨_, row_blocks (by omega) T⟩

private theorem some_tree {n : ℕ} (hn : 0 < n) : Nonempty (Tree n) := by
  cases n with
  | zero => omega
  | succ m => cases m with
    | zero => exact ⟨singletonTree⟩
    | succ j => exact ⟨star _ (by omega)⟩

private theorem tree_forward {n : ℕ} (T : Tree n) : ∀ u v, T.diagram.arc u v → u < v := by
  rintro _ _ ⟨i, rfl, rfl⟩
  exact T.earlier i

/-- A rooted phylogenetic tree on `Fin n`, in its parent coordinates, is a tree presentation:
labels are injective, arcs point forward, and each non-root vertex has a unique earlier parent.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, §1,
arXiv:2001.06093. -/
theorem Tree.isTreePresentation {n : ℕ} (T : Tree n) : T.diagram.IsTreePresentation := by
  refine ⟨?_, T.nonempty, ?_, Or.inl (tree_forward T), ?_, ?_⟩
  · intro i hi
    change i + 1 < T.forks + n at hi
    let j : Fin (T.forks + n - 1) := ⟨i, by omega⟩
    refine ⟨(T.parent j).val, ⟨T.earlier j, j, rfl, rfl⟩, ?_⟩
    rintro _ ⟨_, a, rfl, ha⟩
    have he : a = j := Fin.ext (Nat.succ.inj ha)
    rw [he]
  · rintro _ _ ⟨i, rfl, rfl⟩
    have hf := T.earlier i
    have hi := i.isLt
    change _ < T.forks + n ∧ _ < T.forks + n ∧ _
    omega
  · intro a b h; exact Fin.ext (Nat.add_left_cancel h)
  · intro x; exact Nat.add_lt_add_left x.isLt _

private theorem outgroup_symm {n : ℕ} (D : Diagram n) : Std.Symm D.withOutgroup.arc := by
  constructor
  intro u v h; cases u <;> cases v <;> first | exact h | exact Or.symm h

private theorem outgroup_presentation {n : ℕ} (T : Tree n) :
    T.diagram.withOutgroup.IsTreePresentation := by
  obtain ⟨hp, hs, hb, _, hi, hl⟩ := T.isTreePresentation
  refine ⟨?_, Nat.zero_lt_succ _, ?_, Or.inr (outgroup_symm _), ?_, ?_⟩
  · intro i hi'
    cases i with
    | zero => exact ⟨0, ⟨by decide, rfl⟩, fun a h => by omega⟩
    | succ i =>
      obtain ⟨p, ⟨hlt, he⟩, hub⟩ := hp i (Nat.lt_of_succ_lt_succ hi')
      refine ⟨p + 1, ⟨by omega, Or.inl he⟩, ?_⟩
      rintro (_ | a) ⟨hle, h⟩
      · exact (Nat.succ_ne_zero i h).elim
      · rcases h with h | h
        · exact congrArg Nat.succ (hub a ⟨by omega, h⟩)
        · have := tree_forward T _ _ h; omega
  · intro u v ha
    cases u <;> cases v <;> simp only [Diagram.withOutgroup] at ha ⊢
    · subst_vars; omega
    · subst_vars; omega
    · rcases ha with ha | ha <;> obtain ⟨_, _, _⟩ := hb _ _ ha <;> omega
  · intro x y hxy
    revert hxy
    refine Fin.cases ?_ (fun i => ?_) x <;> refine Fin.cases ?_ (fun j => ?_) y
    · exact fun _ => rfl
    · simp [Diagram.withOutgroup]
    · simp [Diagram.withOutgroup]
    · exact fun he => congrArg Fin.succ (hi (Nat.succ.inj he))
  · intro x
    exact Fin.cases (Nat.zero_lt_succ _) (fun i => Nat.succ_lt_succ (hl i)) x

private theorem of_blocks {n : ℕ} {T N : Diagram n} {e : ℕ → ℕ} (ht : T.IsTreePresentation)
    (hr : (∀ u v, T.arc u v → u < v) ∨ Std.Symm N.arc) (h : SubdivisionBlocks T N id e) :
    HasSpanningSubdivision T N := ⟨ht, hr, id, e, Set.bijOn_id _, h⟩

/-- **Existence of rooted non-binary universal tree-based networks.** For every positive integer
`n`, there is a rooted phylogenetic network on `Fin n` having every rooted phylogenetic tree on
these labels, of arbitrary branching degrees, as a base tree. For `n = 1` the isolated root is
also the leaf.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, Theorem 1 and
§1 (singleton convention), arXiv:2001.06093. -/
theorem exists_rooted_universal (n : ℕ) (hn : 0 < n) : ∃ N : Diagram n, RootedUniversal N := by
  have all (T : Tree n) : HasSpanningSubdivision T.diagram (canopy n) := by
    obtain ⟨e, he⟩ := canopy_blocks T
    exact of_blocks T.isTreePresentation (Or.inl (tree_forward T)) he
  obtain ⟨T⟩ := some_tree hn
  exact ⟨_, canopy_network hn, ⟨T, all T⟩, all⟩

/-- **Existence of unrooted non-binary universal tree-based networks.** For every positive
integer `n`, there is a connected unrooted phylogenetic network on `Fin n` having every unrooted
phylogenetic tree on these labels as a base tree. For `n = 1` the isolated vertex is the leaf;
for `n = 2` the single-edge tree is a base tree.
Sources: Fischer, Galla and Wicke, *Non-binary universal tree-based networks*, Corollary 1 and
§1 (singleton convention), arXiv:2001.06093. -/
theorem exists_unrooted_universal (n : ℕ) (hn : 0 < n) : ∃ N : Diagram n, UnrootedUniversal N := by
  cases n with
  | zero => omega
  | succ m => cases m with
    | zero =>
      have h : HasSpanningSubdivision UnrootedTree.singleton.diagram single := by
        have ht : UnrootedTree.singleton.diagram.IsTreePresentation := by
          refine ⟨fun i h => ?_, Nat.zero_lt_one, fun _ _ h => False.elim h,
            Or.inl (fun _ _ h => False.elim h), fun _ _ _ => Subsingleton.elim ..,
            fun _ => Nat.zero_lt_one⟩
          change i + 1 < 1 at h
          omega
        apply of_blocks (e := id) ht (Or.inl fun _ _ h => False.elim h)
        exact ⟨strictMono_id, rfl, rfl, fun _ => rfl, fun _ _ _ h => False.elim h⟩
      exact ⟨single, single_unrooted, ⟨.singleton, h⟩, fun | .singleton => h⟩
    | succ j =>
      have all (T : Tree (j + 1)) : HasSpanningSubdivision T.diagram.withOutgroup
          (canopy (j + 1)).withOutgroup := by
        obtain ⟨e, he⟩ := canopy_blocks T
        exact of_blocks (outgroup_presentation T) (Or.inr (outgroup_symm _))
          (lift_blocks he (tree_forward T) T.nonempty)
      obtain ⟨T⟩ := some_tree (Nat.zero_lt_succ j)
      refine ⟨_, outgroup_network (canopy_network (Nat.zero_lt_succ j)) (by omega),
        ⟨.outgroup T, all T⟩, ?_⟩
      intro U
      cases U with
      | outgroup Q => exact all Q

end Phylogenetics.UniversalNetwork
