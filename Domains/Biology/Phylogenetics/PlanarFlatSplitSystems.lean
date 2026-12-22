/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Three representations of phylogenetic split systems

We store both sides of every proper unordered split. Pseudolines are specified by plane
charts; networks have an isometric cube embedding independently of their plane drawing.
The oriented-matroid representation uses Handa's tope axioms, not a drawing as an axiom.
-/

@[expose] public section

namespace Phylogenetics.PlanarSplits

open Set

/-- A system of proper, unordered splits of `X`, represented by all their sides:
`A` is present exactly when its complement is, and neither side may be empty.
Sources: Balvočiūtė, Bryant and Spillner, *When can splits be drawn in the plane?*, §2. -/
structure SplitSystem (X : Type*) where
  /-- The family of sides of the splits.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2. -/
  sides : Set (Set X)
  /-- The same split is present in both orientations.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2. -/
  compl_mem : ∀ {A}, A ∈ sides → Aᶜ ∈ sides
  /-- Every represented side is nonempty.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2. -/
  proper : ∀ {A}, A ∈ sides → A.Nonempty

private abbrev Plane := ℝ × ℝ

/-- A system on `X` is flat if its sides are exactly those cut out on distinct labelled
points by a finite arrangement of pseudolines. A plane chart straightens an individual
pseudoline to the vertical axis; no labelled point is on an axis. Each pair meets once,
and each pseudoline has points on both sides of the other (so the meeting is a crossing).
Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.1. -/
def SplitSystem.IsFlat {X : Type*} (S : SplitSystem X) : Prop :=
  ∃ (n : ℕ) (chart : Fin n → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (p : X ↪ (ℝ × ℝ)),
    (∀ i x, (chart i (p x)).1 ≠ 0) ∧
    (∀ i j, i ≠ j → (∃! z, (chart i z).1 = 0 ∧ (chart j z).1 = 0) ∧
      (∃ z, (chart i z).1 = 0 ∧ (chart j z).1 < 0) ∧
      (∃ z, (chart i z).1 = 0 ∧ 0 < (chart j z).1)) ∧
    ∀ A, A ∈ S.sides ↔ ∃ i, A = {x | (chart i (p x)).1 < 0} ∨ A = {x | 0 < (chart i (p x)).1}

/-- A split network on taxa `X` with vertices `V`: taxa label vertices, and graph distance
(including infinity between disconnected vertices) equals Hamming distance in a finite cube.
Changing a bit along an edge specifies its parallel class.
Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.2. -/
structure SplitNetwork (X : Type*) (V : Type*) where
  /-- The undirected graph.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.2. -/
  graph : SimpleGraph V
  /-- The vertex bearing each taxon's label; not every vertex needs a label.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.2. -/
  label : X → V
  /-- The number of cube coordinates.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.2. -/
  dim : ℕ
  /-- The bit vector of each vertex.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.2. -/
  code : V → Fin dim → Bool
  /-- The graph embeds isometrically in the cube.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.2. -/
  isometry : ∀ u v, graph.edist u v = (hammingDist (code u) (code v) : ℕ∞)

/-- The trace of a network drawn at vertex positions `p` is the union of its vertices and
closed straight edge segments, including any isolated vertex.
Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.2. -/
def SplitNetwork.trace {X V : Type*} (N : SplitNetwork X V) (p : V → ℝ × ℝ) : Set (ℝ × ℝ) :=
  range p ∪ {z | ∃ u v, N.graph.Adj u v ∧ z ∈ segment ℝ (p u) (p v)}

/-- A straight-line drawing at `p` is planar if vertices are distinct, no other vertex
lies on an edge, and distinct edge interiors do not intersect. In each cube class the edge
vectors agree up to sign. Every bounded complementary component is convex with all boundary
vertices extreme in its closure (no flat polygon angles). Every used class has an edge on
the boundary of the unbounded complementary component.
Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.2. -/
structure SplitNetwork.IsPlanarDrawing {X V : Type*} (N : SplitNetwork X V)
    (p : V → ℝ × ℝ) : Prop where
  /-- Distinct vertices have distinct positions.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.2. -/
  injective : Function.Injective p
  /-- A closed edge segment contains no vertex other than its endpoints.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.2. -/
  vertices_on_edges : ∀ u v w, N.graph.Adj u v → p w ∈ segment ℝ (p u) (p v) → w = u ∨ w = v
  /-- Edges that meet in their interiors are the same unoriented edge.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.2. -/
  disjoint_interiors : ∀ u v w t, N.graph.Adj u v → N.graph.Adj w t →
    (openSegment ℝ (p u) (p v) ∩ openSegment ℝ (p w) (p t)).Nonempty →
      (u = w ∧ v = t) ∨ (u = t ∧ v = w)
  /-- Parallel edges in one class have equal length.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.2. -/
  parallel : ∀ i, ∃ d, ∀ u v, N.graph.Adj u v → N.code u i ≠ N.code v i →
    p v - p u = d ∨ p v - p u = -d
  /-- Each bounded face is a strictly convex polygon, with its angles tested at vertices.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.2. -/
  internal : ∀ z ∉ N.trace p, let F := connectedComponentIn (N.trace p)ᶜ z
    Bornology.IsBounded F → Convex ℝ F ∧
      ∀ v, p v ∈ frontier F → p v ∈ (closure F).extremePoints ℝ
  /-- Each active edge class has an entire edge incident with an unbounded face.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.2. -/
  external : ∀ i, (∃ u v, N.graph.Adj u v ∧ N.code u i ≠ N.code v i) →
    ∃ u v, N.graph.Adj u v ∧ N.code u i ≠ N.code v i ∧ ∃ z ∉ N.trace p,
      let F := connectedComponentIn (N.trace p)ᶜ z
      ¬ Bornology.IsBounded F ∧ segment ℝ (p u) (p v) ⊆ closure F

/-- A system on `X` has a planar split network representation if a nonempty finite network
has a planar drawing and displays every split of the system: some cube edge changes a
coordinate whose two fibers on labels are the sides of that split.
Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.2, definition. -/
def SplitSystem.HasPlanarRepresentation {X : Type*} (S : SplitSystem X) : Prop :=
  ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (N : SplitNetwork X V) (p : V → ℝ × ℝ),
    N.IsPlanarDrawing p ∧ ∀ A ∈ S.sides, ∃ i b, (∃ u v, N.graph.Adj u v ∧ N.code u i ≠ N.code v i) ∧
      A = {x | N.code (N.label x) i = b}

/-- Handa's tope axioms on any type `X`. For finite `X`, these are the topes of a loop-free
acyclic oriented matroid. Topes are total signs (`true` is positive); the family contains
the all-positive tope and is closed under reversal.
For each partial sign vector restricting a tope, Handa's axiom (T2) holds: overriding a
tope by the restriction either separates some pair of opposite topes, with just its first
completion in the family, or yields a tope for every tope. Acyclicity implies (T0).
Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.3, axioms (T0)–(T2). -/
structure AcyclicTopes (X : Type*) where
  /-- The full-support signs, with no coordinates for loops.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.3. -/
  topes : Set (X → Bool)
  /-- The all-positive sign vector is a tope.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.3. -/
  positive : (fun _ => true) ∈ topes
  /-- Every tope has an opposite.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.3. -/
  opposite : ∀ t ∈ topes, (fun x => !(t x)) ∈ topes
  /-- Handa's third tope axiom for restrictions of topes.
  Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.3. -/
  composition : ∀ v : X → Option Bool,
    (∃ t ∈ topes, ∀ x b, v x = some b → t x = b) →
    (∃ t ∈ topes, (fun x => (v x).getD (t x)) ∈ topes ∧
      (fun x => (v x).getD (!(t x))) ∉ topes) ∨
    ∀ t ∈ topes, (fun x => (v x).getD (t x)) ∈ topes

/-- A partial sign vector is a covector when its composition with every tope is a tope;
`none` is the zero sign and is filled by the corresponding sign of the tope.
Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.3. -/
def AcyclicTopes.IsCovector {X : Type*} (M : AcyclicTopes X) (v : X → Option Bool) : Prop :=
  ∀ t ∈ M.topes, (fun x => (v x).getD (t x)) ∈ M.topes

/-- A nonzero covector is a cocircuit when no nonzero covector has strictly smaller
support by inclusion. Its support consists of its coordinates different from `none`.
Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.3. -/
def AcyclicTopes.IsCocircuit {X : Type*} (M : AcyclicTopes X) (v : X → Option Bool) : Prop :=
  M.IsCovector v ∧ (∃ x, v x ≠ none) ∧ ∀ w, M.IsCovector w → (∃ x, w x ≠ none) →
    ¬ {x | w x ≠ none} ⊂ {x | v x ≠ none}

/-- The oriented matroid has rank `r` if the minimum size of a finite set of coordinates
meeting every cocircuit support is `r`. This is the ground-set rank for a finite matroid.
Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.3. -/
def AcyclicTopes.HasRank {X : Type*} (M : AcyclicTopes X) (r : ℕ) : Prop :=
  let hits := fun B : Finset X => ∀ v, M.IsCocircuit v → ∃ x ∈ B, v x ≠ none
  ∃ B, hits B ∧ B.card = r ∧ ∀ C, hits C → r ≤ C.card

/-- On any type `X`, every split side must be the positive side of a tope in a single
`AcyclicTopes X` of rank three. For finite `X`, this is encoding by a loop-free acyclic
oriented matroid of rank exactly three on the same labels. Reversal supplies the negative
side; the tope family may display further splits.
Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §2.3, definition. -/
def SplitSystem.RankThreeEncoded {X : Type*} (S : SplitSystem X) : Prop :=
  ∃ M : AcyclicTopes X, M.HasRank 3 ∧ ∀ A ∈ S.sides, ∃ t ∈ M.topes, A = {x | t x = true}

/-- On a finite ground type `X`, any rank `r` attained by a loop-free acyclic tope
system is at most the number of labels.
Sources: Derived here from the rank definition in Balvočiūtė, Bryant and Spillner, §2.3. -/
theorem AcyclicTopes.HasRank.le_card {X : Type*} [Fintype X] {M : AcyclicTopes X} {r : ℕ}
    (h : M.HasRank r) : r ≤ Fintype.card X := by
  obtain ⟨B, _, rfl, _⟩ := h
  exact Finset.card_le_univ B

/-- On the two labels `false` and `true`, the sole proper split has the two singleton sides.
Sources: Two-label boundary case derived here from Balvočiūtė, Bryant and Spillner, §2. -/
def twoLabelSplit : SplitSystem Bool where
  sides := {A | ∃ b : Bool, A = {b}}
  compl_mem := by
    rintro A ⟨b, rfl⟩
    refine ⟨!b, ?_⟩
    ext x
    cases x <;> cases b <;> decide
  proper := by rintro A ⟨b, rfl⟩; exact ⟨b, rfl⟩

private def pos : Bool → Plane
  | false => (-1, 0)
  | true => (1, 0)

private theorem pos_injective : Function.Injective pos := by
  intro a b h
  cases a <;> cases b <;> norm_num [pos, Prod.mk.injEq] at *

/-- The proper split on two labels is flat: put the labels at `(-1,0)` and `(1,0)`
and take the vertical axis as the sole pseudoline.
Sources: Explicit two-label example derived here from Balvočiūtė, Bryant and Spillner, §2.1. -/
theorem twoLabelSplit_isFlat : twoLabelSplit.IsFlat := by
  refine ⟨1, fun _ => Homeomorph.refl _, ⟨pos, pos_injective⟩, ?_, ?_, ?_⟩
  · intro i x
    cases x <;> norm_num [pos]
  · exact fun i j hij => (hij (Subsingleton.elim i j)).elim
  · intro A
    have hn : {x | (pos x).1 < 0} = {false} := by ext x; cases x <;> norm_num [pos]
    have hp : {x | 0 < (pos x).1} = {true} := by ext x; cases x <;> norm_num [pos]
    change (∃ b : Bool, A = {b}) ↔ ∃ _ : Fin 1, A = {x | (pos x).1 < 0} ∨ A = {x | 0 < (pos x).1}
    rw [hn, hp]
    constructor
    · rintro ⟨b, rfl⟩
      cases b
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨0, Or.inr rfl⟩
    · rintro ⟨_, h | h⟩
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩

private def oneEdge : SplitNetwork Bool Bool where
  graph := ⊤
  label := id
  dim := 1
  code := fun b _ => b
  isometry := by
    intro a b
    by_cases h : a = b
    · subst b; simp
    · have he : (⊤ : SimpleGraph Bool).edist a b = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr h
      simp [he, hammingDist, h]

private theorem base_edge : oneEdge.graph.Adj false true := Bool.false_ne_true

private theorem trace_horizontal {q : Plane} (hq : q ∈ oneEdge.trace pos) : q.2 = 0 := by
  rcases hq with ⟨b, rfl⟩ | ⟨u, v, _, a, b, _, _, _, rfl⟩
  · cases b <;> rfl
  · cases u <;> cases v <;> simp [pos]

private theorem face_unbounded {K : Set Plane} (hK : ∀ q ∈ K, (q : Plane).2 = 0)
    {p : Plane} (hp : p ∉ K) : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ p) := by
  let f : ℝ → Plane := fun t => (p.1, if 0 ≤ p.2 then p.2 + t else p.2 - t)
  have hf : Continuous f := by dsimp [f]; split <;> fun_prop
  have hzero : f 0 = p := by simp [f]
  have hsub : f '' Ici 0 ⊆ connectedComponentIn Kᶜ p := by
    apply (isPreconnected_Ici.image f hf.continuousOn).subset_connectedComponentIn
      ⟨0, le_rfl, hzero⟩
    rintro _ ⟨t, ht, rfl⟩
    change f t ∉ K
    intro h
    by_cases ht0 : t = 0
    · exact hp (hzero ▸ (ht0 ▸ h))
    · have hy := hK _ h
      change (if 0 ≤ p.2 then p.2 + t else p.2 - t) = 0 at hy
      have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      split at hy <;> linarith
  intro hb
  obtain ⟨C, hC, hbound⟩ := (Metric.isBounded_iff_exists_ge 0).mp hb
  have hdist := hbound (hsub ⟨C + 1, by change 0 ≤ C + 1; linarith, rfl⟩)
    (mem_connectedComponentIn (show p ∈ Kᶜ from hp))
  have hy : dist (f (C + 1)).2 p.2 ≤ C := (le_max_right _ _).trans hdist
  simp only [f, Real.dist_eq] at hy
  split at hy <;> rw [abs_le] at hy <;> linarith [hy.1, hy.2]

private theorem oneEdge_planar : oneEdge.IsPlanarDrawing pos := by
  refine ⟨pos_injective, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v w h _
    change u ≠ v at h
    cases u <;> cases v <;> cases w <;> simp_all
  · intro u v w t huv hwt _
    change u ≠ v at huv
    change w ≠ t at hwt
    cases u <;> cases v <;> cases w <;> cases t <;> simp_all
  · intro i
    refine ⟨(2, 0), ?_⟩
    intro u v huv _
    change u ≠ v at huv
    cases u <;> cases v <;> norm_num [pos] at *
  · intro z hz _ hb
    exact (face_unbounded (fun _ h => trace_horizontal h) hz hb).elim
  · intro i _
    let z : Plane := (0, 1)
    have hz : z ∉ oneEdge.trace pos := by
      intro h
      have hy := trace_horizontal h
      norm_num [z] at hy
    refine ⟨false, true, base_edge, Bool.false_ne_true, z, hz,
      face_unbounded (fun _ h => trace_horizontal h) hz, ?_⟩
    let H : Set Plane := univ ×ˢ Ioi 0
    have hH : H ⊆ connectedComponentIn (oneEdge.trace pos)ᶜ z := by
      apply (isPreconnected_univ.prod isPreconnected_Ioi).subset_connectedComponentIn
      · exact ⟨mem_univ _, by norm_num [z]⟩
      · intro q hq ht
        exact (ne_of_gt hq.2) (trace_horizontal ht)
    intro q hq
    have hq0 := trace_horizontal (show q ∈ oneEdge.trace pos from
      Or.inr ⟨false, true, base_edge, hq⟩)
    apply closure_mono hH
    rw [show H = univ ×ˢ Ioi (0 : ℝ) from rfl, closure_prod_eq, closure_univ, closure_Ioi]
    exact ⟨mem_univ _, hq0.ge⟩

/-- The proper split on two labels has a planar representation by the labelled endpoints of
a single horizontal edge. Its one coordinate class is on the outer face and it has no bounded face.
Sources: Explicit two-label example derived here from Balvočiūtė, Bryant and Spillner, §2.2. -/
theorem twoLabelSplit_hasPlanarRepresentation : twoLabelSplit.HasPlanarRepresentation := by
  refine ⟨Bool, inferInstance, inferInstance, oneEdge, pos, oneEdge_planar, ?_⟩
  rintro A ⟨b, rfl⟩
  exact ⟨(0 : Fin 1), b, ⟨false, true, base_edge, Bool.false_ne_true⟩, rfl⟩

/-- No loop-free acyclic oriented matroid on two labels has rank three; in particular
this holds independently of which splits one asks its topes to encode.
Sources: Derived here from the rank definition in Balvočiūtė, Bryant and Spillner, §2.3. -/
theorem not_hasRank_three_of_card_two {X : Type*} [Fintype X] (hX : Fintype.card X = 2)
    (M : AcyclicTopes X) : ¬ M.HasRank 3 := by
  intro h
  have := h.le_card
  omega

/-- The split into the two singleton Boolean labels is flat and has a planar split network,
but is not encoded by any loop-free acyclic rank-three oriented matroid on those same labels.
Sources: Counterexample derived here from Balvočiūtė, Bryant and Spillner, §§2.1–2.4. -/
theorem twoLabelSplit_counterexample :
    twoLabelSplit.IsFlat ∧ twoLabelSplit.HasPlanarRepresentation ∧
      ¬ twoLabelSplit.RankThreeEncoded := by
  refine ⟨twoLabelSplit_isFlat, twoLabelSplit_hasPlanarRepresentation, ?_⟩
  rintro ⟨M, hr, _⟩
  exact not_hasRank_three_of_card_two (X := Bool) (by decide) M hr

end Phylogenetics.PlanarSplits
