/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-!
# Leaf restrictions and tight classes of phylogenetic networks

We count networks up to label-preserving isomorphism. Label `i : ℕ` represents taxon `i + 1`,
so a sample on subsets of `[n]` allows every leaf set contained in `Finset.range n`.
The ancestral root edge is retained, even when just one leaf is selected. The empty selection
has no network: the counts in Section 2 start with one leaf.

Besides the zero-or-one law for a tight class, we prove the single-subclass test of Section 3.1:
for a class not closed under restriction, tightness can be tested on its largest closed subclass.
-/

@[expose] public section

namespace PhylogeneticNetwork

open Filter Topology

/-- A presentation of a binary phylogenetic network on leaf set `X` with `v` numbered vertices.
The finite simple digraph is acyclic and rooted. The planted root has degrees `(0,1)`; each other
vertex is a leaf `(1,0)`, a tree vertex `(1,2)`, or a reticulation `(2,1)`. The leaves are labeled
bijectively by `X`. An encoded label `i` denotes the positive taxon `i + 1`.

Sources: M. Fuchs and M. Steel, “A dichotomy law for certain classes of phylogenetic networks”,
Bull. Math. Biol. 87 (2025), 153, §1.1, https://doi.org/10.1007/s11538-025-01536-9. -/
structure Presentation (X : Finset ℕ) (v : ℕ) where
  root : Fin v
  edges : Finset (Fin v × Fin v)
  label : X → Fin v
  injective_label : Function.Injective label
  acyclic : (Digraph.mk (fun a b => (a, b) ∈ edges)).IsAcyclic
  reachable : ∀ a, Relation.ReflTransGen (fun i j => (i, j) ∈ edges) root a
  degrees : ∀ a,
    let indeg := (edges.filter fun p => p.2 = a).card
    let outdeg := (edges.filter fun p => p.1 = a).card
    (a = root ∧ indeg = 0 ∧ outdeg = 1) ∨
      (a ≠ root ∧ ((indeg = 1 ∧ outdeg = 0) ∨ (indeg = 1 ∧ outdeg = 2) ∨
        (indeg = 2 ∧ outdeg = 1)))
  leaves : ∀ a, a ∈ Set.range label ↔ ∀ b, (a, b) ∉ edges

private instance (X : Finset ℕ) (v : ℕ) : Finite (Presentation X v) := by
  apply Finite.of_injective (fun p : Presentation X v => (p.root, p.edges, p.label))
  rintro ⟨_, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _⟩ h
  grind

/-- Two presentations on the same taxa and number of vertices are isomorphic when a permutation
of the vertices carries root to root, preserves adjacency in both directions and fixes every
leaf label.

Sources: Fuchs and Steel (2025), §1.1, https://doi.org/10.1007/s11538-025-01536-9. -/
def Presentation.Isomorphic {X : Finset ℕ} {v : ℕ} (p q : Presentation X v) : Prop :=
  ∃ e : Equiv.Perm (Fin v), e p.root = q.root ∧
    (∀ a b, (a, b) ∈ p.edges ↔ (e a, e b) ∈ q.edges) ∧ ∀ i, e (p.label i) = q.label i

/-- A network is specified by its leaf set, its number of vertices, and its presentation modulo
root- and leaf-label-preserving digraph isomorphism. The numbering of internal vertices is not
part of the counted object.

Sources: Fuchs and Steel (2025), §§1.1–1.2, https://doi.org/10.1007/s11538-025-01536-9. -/
structure Network where
  taxa : Finset ℕ
  vertices : ℕ
  shape : Quot (Presentation.Isomorphic (X := taxa) (v := vertices))

/-- `M` is a relabeling of `N` if their underlying rooted digraphs are isomorphic after forgetting
leaf labels. Since the label maps are bijections onto the leaves, this allows precisely the
assignments of distinct positive taxa to those leaves.

Sources: Fuchs and Steel (2025), §1.2 (P1), https://doi.org/10.1007/s11538-025-01536-9. -/
def IsRelabeling (M N : Network) : Prop :=
  ∃ (p : Presentation M.taxa M.vertices) (q : Presentation N.taxa N.vertices),
    Quot.mk _ p = M.shape ∧ Quot.mk _ q = N.shape ∧
    ∃ e : Fin M.vertices ≃ Fin N.vertices, e p.root = q.root ∧
      ∀ a b, (a, b) ∈ p.edges ↔ (e a, e b) ∈ q.edges

/-- A single suppression replaces the edges `u → x → w` by `u → w`, where `u` is the unique
predecessor of `x`, `w` its unique successor, and both differ from `x`. Taking the union as a
relation coalesces double edges. The suppressed vertex is isolated in the original numbering.

Sources: Fuchs and Steel (2025), §1.2 and Fig. 3, https://doi.org/10.1007/s11538-025-01536-9. -/
def Suppresses {V : Type*} (A B : V → V → Prop) : Prop :=
  ∃ u x w, x ≠ u ∧ x ≠ w ∧ (∀ a, A a x ↔ a = u) ∧ (∀ b, A x b ↔ b = w) ∧
    ∀ a b, B a b ↔ (A a b ∧ a ≠ x ∧ b ≠ x) ∨ (a = u ∧ b = w)

/-- `M` is a leaf restriction of `N` if its taxa are a subset of those of `N` and its graph is
obtained by retaining the edges on paths to those taxa and suppressing vertices with one parent
and one child until a binary network remains. Edges are relations, so two parallel edges produced
by a suppression become one. The final embedding preserves the ancestral root and the retained
leaf labels; vertices from which all incident edges have been removed are discarded.

Sources: Fuchs and Steel (2025), §1.2 and Fig. 3, https://doi.org/10.1007/s11538-025-01536-9. -/
def IsLeafRestriction (M N : Network) : Prop :=
  ∃ (h : M.taxa ⊆ N.taxa) (p : Presentation M.taxa M.vertices)
      (q : Presentation N.taxa N.vertices),
    Quot.mk _ p = M.shape ∧ Quot.mk _ q = N.shape ∧
    ∃ (B : Fin N.vertices → Fin N.vertices → Prop) (e : Fin M.vertices ↪ Fin N.vertices),
      Relation.ReflTransGen Suppresses
        (fun a b => (a, b) ∈ q.edges ∧ ∃ i : M.taxa,
          Relation.ReflTransGen (fun u w => (u, w) ∈ q.edges) b (q.label ⟨i, h i.2⟩)) B ∧
      e p.root = q.root ∧ (∀ i : M.taxa, e (p.label i) = q.label ⟨i, h i.2⟩) ∧
      ∀ a b, B a b ↔ ∃ u w, (u, w) ∈ p.edges ∧ e u = a ∧ e w = b

/-- A class of binary networks satisfies (P1) if relabelings remain in the class and (P2) if
one function of the leaf count bounds the number of vertices of every member.

Sources: Fuchs and Steel (2025), §1.2 (P1–P2), https://doi.org/10.1007/s11538-025-01536-9. -/
def IsNetworkClass (C : Set Network) : Prop :=
  (∀ ⦃N⦄, N ∈ C → ∀ ⦃M⦄, IsRelabeling M N → M ∈ C) ∧
    ∃ f : ℕ → ℕ, ∀ N ∈ C, N.vertices ≤ f N.taxa.card

/-- A closed network class satisfies (P1) relabeling invariance, (P2) a vertex bound depending
only on the leaf count, and (P3) closure under restriction to leaf subsets.

Sources: Fuchs and Steel (2025), §1.3 (P1–P3), https://doi.org/10.1007/s11538-025-01536-9. -/
def IsRestrictionClosed (C : Set Network) : Prop :=
  IsNetworkClass C ∧ ∀ ⦃N⦄, N ∈ C → ∀ ⦃M⦄, IsLeafRestriction M N → M ∈ C

/-- `sample N n` consists of all members of `N` whose leaf labels belong to `[n]`, not just members
using every label. In zero-based indices the allowed labels are `0, …, n - 1`.

Sources: Fuchs and Steel (2025), §1.2, https://doi.org/10.1007/s11538-025-01536-9. -/
def sample (N : Set Network) (n : ℕ) : Set Network :=
  {p | p ∈ N ∧ p.taxa ⊆ Finset.range n}

/-- If `N` is a network class satisfying (P1–P2), then for every `n` its sample on subsets of
`[n]` is finite: (P2) bounds the number of vertices for each of finitely many leaf sets.

Sources: Fuchs and Steel (2025), §1.2, footnote 1, https://doi.org/10.1007/s11538-025-01536-9. -/
theorem IsNetworkClass.finite_sample {N : Set Network} (hN : IsNetworkClass N) (n : ℕ) :
    (sample N n).Finite := by
  classical
  obtain ⟨f, hf⟩ := hN.2
  let fibre (X : Finset ℕ) (v : ℕ) := Set.range (Network.mk X v)
  have hfin (X : Finset ℕ) (v : ℕ) : (fibre X v).Finite := Set.finite_range _
  have cover := (Finset.range n).powerset.finite_toSet.biUnion (t := fun X =>
    ⋃ v ∈ (Finset.range (f X.card + 1) : Set ℕ), fibre X v) (fun X _ =>
      (Finset.range (f X.card + 1)).finite_toSet.biUnion (fun v _ => hfin X v))
  apply cover.subset
  rintro ⟨X, v, p⟩ ⟨h, hX⟩
  exact Set.mem_iUnion₂.mpr ⟨X, Finset.mem_powerset.mpr hX, Set.mem_iUnion₂.mpr
    ⟨v, Finset.mem_range.mpr (Nat.lt_succ_of_le (hf _ h)), p, rfl⟩⟩

/-- Relative proportion `|C ∩ Nₙ| / |Nₙ|`, where `Nₙ` allows all subsets of `[n]` as leaf sets.
For a network class the sets counted are finite. The expression uses `Set.ncard` (zero on
infinite sets outside that setting) and gives zero when `Nₙ` is empty.

Sources: Fuchs and Steel (2025), §3.1, equation (3), https://doi.org/10.1007/s11538-025-01536-9. -/
noncomputable def proportion (C N : Set Network) (n : ℕ) : ℝ :=
  ((C ∩ sample N n).ncard : ℝ) / (sample N n).ncard

/-- A tight class satisfies (P1–P2); every subclass satisfying (P1–P3) either equals the ambient
class or has proportion tending to zero as the label bound tends to infinity.

Sources: Fuchs and Steel (2025), §3.1, equation (3), https://doi.org/10.1007/s11538-025-01536-9. -/
def IsTight (N : Set Network) : Prop :=
  IsNetworkClass N ∧ ∀ C ⊆ N, IsRestrictionClosed C →
    C = N ∨ Tendsto (proportion C N) atTop (𝓝 0)

/-- For a nonempty tight class `N` and a closed subclass `C ⊆ N`, the proportion tends to one if
`C = N`, and to zero if `C ≠ N`. Nonemptiness ensures the denominator is eventually positive.

Sources: Fuchs and Steel (2025), §§1.2 and 3.1, https://doi.org/10.1007/s11538-025-01536-9;
the full-class limit is derived here. -/
theorem IsTight.dichotomy {C N : Set Network} (hN : IsTight N) (hne : N.Nonempty)
    (hsub : C ⊆ N) (hC : IsRestrictionClosed C) :
    (C = N ∧ Tendsto (proportion C N) atTop (𝓝 1)) ∨
      (C ≠ N ∧ Tendsto (proportion C N) atTop (𝓝 0)) := by
  by_cases heq : C = N
  · subst C
    refine Or.inl ⟨rfl, tendsto_const_nhds.congr' ?_⟩
    obtain ⟨p, hp⟩ := hne
    obtain ⟨m, hm⟩ := p.taxa.exists_nat_subset_range
    filter_upwards [eventually_ge_atTop m] with n hn
    have hmem : p ∈ sample N n := ⟨hp, hm.trans (Finset.range_mono hn)⟩
    have hpos := Set.ncard_ne_zero_of_mem hmem (hN.1.finite_sample n)
    have hslice : N ∩ sample N n = sample N n := Set.inter_eq_right.mpr fun _ h => h.1
    simp [proportion, hslice, hpos]
  · exact Or.inr ⟨heq, (hN.2 C hsub hC).resolve_left heq⟩

/-- For every tight class `N` and restriction-closed subclass `C ⊆ N`, the relative proportion
converges to zero or to one. This includes the empty ambient class, for which all the sampled
proportions are zero by the division convention.

Sources: Fuchs and Steel (2025), §3.1, https://doi.org/10.1007/s11538-025-01536-9;
the limit formulation with the empty case is derived here. -/
theorem IsTight.tendsto_zero_or_one {C N : Set Network} (hN : IsTight N) (hsub : C ⊆ N)
    (hC : IsRestrictionClosed C) :
    Tendsto (proportion C N) atTop (𝓝 0) ∨ Tendsto (proportion C N) atTop (𝓝 1) := by
  rcases N.eq_empty_or_nonempty with rfl | hne
  · left
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have h0 : sample ∅ n = ∅ := by ext p; simp [sample]
    simp [proportion, h0]
  · rcases hN.dichotomy hne hsub hC with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr h
    · exact Or.inl h

/-- The union of all restriction-closed subclasses of `N`: membership means that some subclass
satisfying (P1–P3) contains the network and is contained in `N`.

Sources: Fuchs and Steel (2025), §3.1, https://doi.org/10.1007/s11538-025-01536-9. -/
def closedCore (N : Set Network) : Set Network :=
  {p | ∃ C ⊆ N, IsRestrictionClosed C ∧ p ∈ C}

/-- For a class `N` satisfying (P1–P2), the union of its closed subclasses is the greatest closed
subclass. In particular the common vertex bound comes from `N`, not from an unbounded choice of
bounds for the classes in the union.

Sources: Fuchs and Steel (2025), §3.1, https://doi.org/10.1007/s11538-025-01536-9. -/
theorem IsNetworkClass.isGreatest_closedCore {N : Set Network} (hN : IsNetworkClass N) :
    IsGreatest {C : Set Network | C ⊆ N ∧ IsRestrictionClosed C} (closedCore N) := by
  have hsub : closedCore N ⊆ N := by
    rintro p ⟨C, hCN, _, hp⟩
    exact hCN hp
  refine ⟨⟨hsub, ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
  · rintro _ ⟨C, hCN, hC, hp⟩ M hM
    exact ⟨C, hCN, hC, hC.1.1 hp hM⟩
  · obtain ⟨f, hf⟩ := hN.2
    exact ⟨f, fun p hp => hf p (hsub hp)⟩
  · rintro _ ⟨C, hCN, hC, hp⟩ M hM
    exact ⟨C, hCN, hC, hC.2 hp hM⟩
  · intro C hC p hp
    exact ⟨C, hC.1, hC.2, hp⟩

/-- A network class satisfying (P1–P2) but not closed under leaf restriction is tight if and
only if its greatest closed subclass has limiting proportion zero.

Sources: Fuchs and Steel (2025), §3.1, https://doi.org/10.1007/s11538-025-01536-9. -/
theorem isTight_iff_closedCore {N : Set Network} (hN : IsNetworkClass N)
    (hopen : ¬ IsRestrictionClosed N) :
    IsTight N ↔ Tendsto (proportion (closedCore N) N) atTop (𝓝 0) := by
  have hG := hN.isGreatest_closedCore
  constructor
  · intro ht
    exact (ht.2 _ hG.1.1 hG.1.2).resolve_left fun heq => hopen (heq ▸ hG.1.2)
  · intro hlim
    refine ⟨hN, fun C hsub hC => Or.inr ?_⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    · intro n
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · intro n
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Nat.cast_le.mpr
      exact Set.ncard_le_ncard (fun _ hp => ⟨hG.2 ⟨hsub, hC⟩ hp.1, hp.2⟩)
        ((hN.finite_sample n).subset Set.inter_subset_right)

end PhylogeneticNetwork
