/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Reconstruction of projection distances

This file copies this repository's formalization of Bestvina, Bromberg, Fujiwara and Sisto's paper
*Acylindrical actions on projection complexes*, arXiv:1711.08722v1, Theorem 4.1 (p. 9) and the
consequences of Theorems 3.5 and 3.9. The producer of the legacy Lean source is unverified.
Source contribution at
`FormalizedPapers/GroupTheory/BestvinaBrombergFujiwaraSisto2017/ProjectionComplexes/Reconstruction.lean`.
-/

open Set
open scoped ENNReal NNReal

universe u v w

namespace ProjectionComplex

@[expose] public section

/-- The coarse projection axioms (P0)-(P4), with distances evaluated away from the projecting index. -/
structure ProjectionAxioms {I : Type*} (d : I → I → I → ℝ≥0∞)
    (t : ℝ≥0∞) : Prop where
  diagonal : ∀ y x, x ≠ y → d y x x ≤ t
  behrstock : ∀ y x z, x ≠ y → z ≠ y → x ≠ z →
    t < d y x z → d x y z ≤ t
  finite : ∀ x z, {y | y ≠ x ∧ y ≠ z ∧ t < d y x z}.Finite
  symmetry : ∀ y x z, x ≠ y → z ≠ y → d y x z = d y z x
  triangle : ∀ y x z w, x ≠ y → z ≠ y → w ≠ y →
    d y x w ≤ d y x z + d y z w

/-- The strong projection axioms (SP1)-(SP5), including the exact fourth-space identity. -/
structure StrongProjectionAxioms {I : Type*} (d : I → I → I → ℝ≥0∞)
    (t : ℝ≥0∞) : Prop where
  symmetry : ∀ y x z, x ≠ y → z ≠ y → d y x z = d y z x
  triangle : ∀ y x z w, x ≠ y → z ≠ y → w ≠ y →
    d y x w ≤ d y x z + d y z w
  strong : ∀ y x z, x ≠ y → z ≠ y → x ≠ z → t < d y x z →
    ∀ w, w ≠ z → d z x w = d z y w
  diagonal : ∀ y x, x ≠ y → d y x x ≤ t
  finite : ∀ x z, {y | y ≠ x ∧ y ≠ z ∧ t < d y x z}.Finite

/-- An action by fiber isometries compatible with the given action on the index set. -/
structure IsometricFamilyAction {I : Type u} (Y : I → Type v) [∀ y, MetricSpace (Y y)]
    (G : Type w) [Group G] [MulAction G I] where
  /-- The isometry from each fiber to the fiber at its translated index. -/
  fiber : ∀ g : G, ∀ y, Y y ≃ᵢ Y (g • y)
  /-- The fiber isometry for the identity fixes the point in the total space. -/
  one_fiber : ∀ y (a : Y y), Sigma.mk ((1 : G) • y) (fiber 1 y a) = Sigma.mk y a
  /-- The fiber isometry for a product agrees with successive transport in the total space. -/
  mul_fiber : ∀ g h : G, ∀ y (a : Y y),
    Sigma.mk ((g * h) • y) (fiber (g * h) y a) =
      Sigma.mk (g • (h • y)) (fiber g (h • y) (fiber h y a))

/-- Indices other than the two endpoints with projection distance strictly above the threshold. -/
def largeProjections {I : Type*} (d : I → I → I → ℝ≥0∞) (K : ℝ≥0∞)
    (x z : I) : Set I := {y | y ≠ x ∧ y ≠ z ∧ K < d y x z}

/-- A large projection differs from the endpoints and exceeds the threshold strictly. -/
theorem mem_largeProjections {I : Type*} {d : I → I → I → ℝ≥0∞} {K : ℝ≥0∞} {x z y : I} :
    y ∈ largeProjections d K x z ↔ y ≠ x ∧ y ≠ z ∧ K < d y x z :=
  Iff.rfl

end

end ProjectionComplex

namespace SimpleGraph

@[expose] public section

/-- A preconnected graph quasi-isometric to an acyclic preconnected graph on its vertex metric.
The empty graph is admitted, with the empty tree as witness. -/
def IsQuasiTree {I : Type u} (Q : SimpleGraph I) : Prop :=
  Q.Preconnected ∧ ∃ (V : Type u) (T : SimpleGraph V) (f : I → V) (L C : ℝ),
    T.Preconnected ∧ T.IsAcyclic ∧ 1 ≤ L ∧ 0 ≤ C ∧
    (∀ x z, (T.dist (f x) (f z) : ℝ) ≤ L * (Q.dist x z : ℝ) + C ∧
      (Q.dist x z : ℝ) ≤ L * (T.dist (f x) (f z) : ℝ) + C) ∧
    ∀ a, ∃ x, (T.dist (f x) a : ℝ) ≤ C

/-- A group action is acylindrical on the graph's vertices if, for every positive displacement
bound, there is a uniform bound on the number of elements moving each of two sufficiently
distant vertices by at most that displacement. This predicate is intended for preconnected
graphs, since `SimpleGraph.dist` is zero between components. The action need not be isometric. -/
def IsAcylindrical {I : Type*} (G : Type*) [Group G] [MulAction G I]
    (Q : SimpleGraph I) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ (L : ℝ) (B : ℕ), 0 < L ∧ 0 < B ∧ ∀ x z,
    L ≤ (Q.dist x z : ℝ) →
    {g : G | (Q.dist x (g • x) : ℝ) ≤ D ∧ (Q.dist z (g • z) : ℝ) ≤ D}.encard ≤ B

/-- The projection graph joins distinct indices when the set of large projections is empty
in at least one direction. For symmetric projection distances the two directions agree. -/
def projectionGraph {I : Type*} (d : I → I → I → ℝ≥0∞) (K : ℝ≥0∞) : SimpleGraph I :=
  SimpleGraph.fromRel (fun x z => ProjectionComplex.largeProjections d K x z = ∅)

/-- Adjacency in the projection graph, including the symmetrization for arbitrary distances. -/
theorem projectionGraph_adj {I : Type*} (d : I → I → I → ℝ≥0∞) (K : ℝ≥0∞) (x z : I) :
    (projectionGraph d K).Adj x z ↔
      x ≠ z ∧ (ProjectionComplex.largeProjections d K x z = ∅ ∨ ProjectionComplex.largeProjections d K z x = ∅) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The real-valued vertex distance of a preconnected graph as a pseudometric.
The preconnectedness hypothesis ensures the triangle inequality. -/
noncomputable abbrev graphPseudoMetric {I : Type*} (Q : SimpleGraph I) (hQ : Q.Preconnected) :
    PseudoMetricSpace I where
  dist x z := (Q.dist x z : ℝ)
  dist_self x := by simp
  dist_comm x z := by simp [SimpleGraph.dist_comm]
  dist_triangle x y z := by
    have := (hQ x y).dist_triangle_left z
    exact_mod_cast this

/-- The pseudometric induced by a preconnected graph casts its combinatorial distance to `ℝ`. -/
@[simp]
theorem graphPseudoMetric_dist {I : Type*} (Q : SimpleGraph I) (hQ : Q.Preconnected) (x z : I) :
    @Dist.dist I (graphPseudoMetric Q hQ).toDist x z = (Q.dist x z : ℝ) :=
  rfl

/-- A graph is a quasi-tree exactly when its preconnected vertex graph is quasi-isometric to
a preconnected acyclic graph, using their vertex pseudometrics. -/
theorem isQuasiTree_iff_quasiIsometric {I : Type u} (Q : SimpleGraph I) :
    Q.IsQuasiTree ↔ ∃ hQ : Q.Preconnected, ∃ (V : Type u) (T : SimpleGraph V)
      (hT : T.Preconnected), T.IsAcyclic ∧
      @Metric.QuasiIsometric I V (graphPseudoMetric Q hQ) (graphPseudoMetric T hT) := by
  constructor
  · rintro ⟨hQ, V, T, f, L, C, hT, hac, hL, hC, hd, hdense⟩
    refine ⟨hQ, V, T, hT, hac, f, L, C, ⟨hL, hC, fun x z => ⟨?_, (hd x z).1⟩⟩, hdense⟩
    have h1 := (hd x z).2
    have hL0 : 0 < L := by linarith
    change (Q.dist x z : ℝ) / L - C ≤ (T.dist (f x) (f z) : ℝ)
    rw [div_sub' (ne_of_gt hL0), div_le_iff₀ hL0]
    nlinarith
  · rintro ⟨hQ, V, T, hT, hac, f, L, C, ⟨hL, hC, hd⟩, hdense⟩
    refine ⟨hQ, V, T, f, L, L * C, hT, hac, hL, by positivity, fun x z => ⟨?_, ?_⟩, fun a => ?_⟩
    · have := (hd x z).2
      change (T.dist (f x) (f z) : ℝ) ≤ L * (Q.dist x z : ℝ) + C at this
      nlinarith
    · have hEmbedding : @Metric.IsQuasiIsometricEmbedding I V
          (graphPseudoMetric Q hQ) (graphPseudoMetric T hT) f L C := ⟨hL, hC, hd⟩
      have := @Metric.IsQuasiIsometricEmbedding.dist_le_mul_add I V
        (graphPseudoMetric Q hQ) (graphPseudoMetric T hT) f L C hEmbedding x z
      change (Q.dist x z : ℝ) ≤ L * ((T.dist (f x) (f z) : ℝ) + C) at this
      simpa only [mul_add] using this
    · obtain ⟨x, hx⟩ := hdense a
      change (T.dist (f x) a : ℝ) ≤ C at hx
      exact ⟨x, by nlinarith⟩

end

end SimpleGraph

namespace ProjectionComplex

open SimpleGraph

namespace Reconstruction


private lemma cut {a b c s u : ℝ≥0∞} (h : c ≤ a + b)
    (hc : s + u < c) (hb : b ≤ u) : s < a := by
  by_contra hn
  exact (not_lt_of_ge (h.trans (add_le_add (le_of_not_gt hn) hb))) hc

private lemma cut_mul
    {t : ℝ≥0∞}
    {a b : ℝ≥0∞} (h : a ≤ b + 2 * t)
    {n : ℕ} (hn : ((n : ℝ≥0∞) + 2) * t < a) : (n : ℝ≥0∞) * t < b := by
  apply cut h _ le_rfl
  simpa [add_mul] using hn

private lemma triangle_four
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {y a b c e : I}
    (ha : a ≠ y) (hb : b ≠ y) (hc : c ≠ y) (he : e ≠ y) :
    d y a e ≤ d y a b + d y b c + d y c e := by
  exact (h.triangle y a c e ha hc he).trans
    (add_le_add (h.triangle y a b c ha hb hc) le_rfl)

private lemma other_behrstock
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {y x z : I}
    (hxy : x ≠ y) (hzy : z ≠ y) (hxz : x ≠ z) (hb : t < d y x z) :
    d z x y ≤ t := by
  rw [h.symmetry z x y hxz hzy.symm]
  apply h.behrstock y z x hzy hxy hxz.symm
  simpa only [h.symmetry y z x hzy hxy] using hb

private def Between
    {I : Type*}
    (d : I → I → I → ℝ≥0∞) (t : ℝ≥0∞) (a x b : I) : Prop :=
  x = a ∨ x = b ∨ (a ≠ x ∧ b ≠ x ∧ 2 * t < d x a b)

private def Hull
    {I : Type*}
    (d : I → I → I → ℝ≥0∞) (t : ℝ≥0∞) (x z : I) : Set (I × I) :=
  {p | Between d t p.1 x p.2 ∧ Between d t p.1 z p.2}

private lemma hull_self
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (x z : I) : (x, z) ∈ Hull d t x z :=
  ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩

private lemma hull_swap
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (x z : I) : Hull d t x z = Hull d t z x := by
  ext p
  exact and_comm

private lemma between_reverse
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {a x b : I} :
    Between d t a x b ↔ Between d t b x a := by
  constructor
  · rintro (rfl | rfl | ⟨ha, hb, hd⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hb, ha, by rwa [h.symmetry x b a hb ha]⟩)
  · rintro (rfl | rfl | ⟨hb, ha, hd⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨ha, hb, by rwa [h.symmetry x a b ha hb]⟩)

private lemma between_endpoint_close
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {a x b : I}
    (hx : x ≠ a) (hb : b ≠ a) (hp : Between d t a x b) : d a x b ≤ t := by
  rcases hp with hp | hp | ⟨ha, hbx, hd⟩
  · exact (hx hp).elim
  · subst x
    exact h.diagonal a b hb
  · have htx : t ≤ 2 * t := by simp [two_mul]
    exact h.behrstock x a b ha hbx hb.symm (htx.trans_lt hd)

private lemma hull_avoids
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {y x z a b : I}
    (hxy : x ≠ y) (hzy : z ≠ y) (hd : 2 * t < d y x z)
    (hp : (a, b) ∈ Hull d t x z) : a ≠ y ∧ b ≠ y := by
  have avoid : ∀ a b, (a, b) ∈ Hull d t x z → a ≠ y := by
    intro a b hp hay
    subst a
    by_cases hby : b = y
    · subst b
      rcases hp.1 with hx | hx | ⟨hyx, hyx', hd'⟩
      · exact hxy hx
      · exact hxy hx
      · have hh := h.diagonal x y hyx
        have ht : t ≤ 2 * t := by simp [two_mul]
        exact (not_lt_of_ge (hh.trans ht)) hd'
    · have hx := between_endpoint_close h hxy hby hp.1
      have hz := between_endpoint_close h hzy hby hp.2
      rw [h.symmetry y z b hzy hby] at hz
      have := (h.triangle y x b z hxy hby hzy).trans (add_le_add hx hz)
      exact (not_lt_of_ge (by simpa [two_mul] using this)) hd
  refine ⟨avoid a b hp, avoid b a ?_⟩
  exact ⟨(between_reverse h).mp hp.1, (between_reverse h).mp hp.2⟩

private lemma between_close
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {y x a b : I}
    (hxy : x ≠ y) (hay : a ≠ y) (hby : b ≠ y)
    (hp : Between d t a x b) : d y x a ≤ t ∨ d y x b ≤ t := by
  rcases hp with rfl | rfl | ⟨hax, hbx, hd⟩
  · exact Or.inl (h.diagonal y x hxy)
  · exact Or.inr (h.diagonal y x hxy)
  · by_cases haxlarge : t < d x a y
    · left
      rw [h.symmetry y x a hxy hay]
      exact other_behrstock h hax hxy.symm hay haxlarge
    · right
      have hsmall := le_of_not_gt haxlarge
      have hlarge : t < d x y b := by
        apply cut (by simpa [add_comm] using h.triangle x a y b hax hxy.symm hbx)
          (by simpa [two_mul] using hd) hsmall
      exact h.behrstock x y b hxy.symm hbx hby.symm hlarge

private lemma hull_close
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {y x z a b : I}
    (hxy : x ≠ y) (hzy : z ≠ y) (hd : 2 * t < d y x z)
    (hp : (a, b) ∈ Hull d t x z) :
    (d y x a ≤ t ∧ d y z b ≤ t) ∨ (d y x b ≤ t ∧ d y z a ≤ t) := by
  obtain ⟨hay, hby⟩ := hull_avoids h hxy hzy hd hp
  have impossible (c : I) (hc : c ≠ y) (hx : d y x c ≤ t) (hz : d y z c ≤ t) : False := by
    rw [h.symmetry y z c hzy hc] at hz
    have hh := (h.triangle y x c z hxy hc hzy).trans (add_le_add hx hz)
    exact (not_lt_of_ge (by simpa [two_mul] using hh)) hd
  rcases between_close h hxy hay hby hp.1 with hxa | hxb
  · rcases between_close h hzy hay hby hp.2 with hza | hzb
    · exact (impossible a hay hxa hza).elim
    · exact Or.inl ⟨hxa, hzb⟩
  · rcases between_close h hzy hay hby hp.2 with hza | hzb
    · exact Or.inr ⟨hxb, hza⟩
    · exact (impossible b hby hxb hzb).elim

private lemma hull_bounds
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {y x z a b : I}
    (hxy : x ≠ y) (hzy : z ≠ y) (hd : 2 * t < d y x z)
    (hp : (a, b) ∈ Hull d t x z) :
    d y a b ≤ d y x z + 2 * t ∧ d y x z ≤ d y a b + 2 * t := by
  obtain ⟨hay, hby⟩ := hull_avoids h hxy hzy hd hp
  have aux (a b : I) (hay : a ≠ y) (hby : b ≠ y)
      (hxa : d y x a ≤ t) (hzb : d y z b ≤ t) :
      d y a b ≤ d y x z + 2 * t ∧ d y x z ≤ d y a b + 2 * t := by
    have hax : d y a x ≤ t := by rwa [h.symmetry y a x hay hxy]
    have hbz : d y b z ≤ t := by rwa [h.symmetry y b z hby hzy]
    constructor
    · calc
        d y a b ≤ d y a x + d y x z + d y z b := triangle_four h hay hxy hzy hby
        _ ≤ t + d y x z + t := add_le_add (add_le_add hax le_rfl) hzb
        _ = d y x z + 2 * t := by simp [two_mul, add_comm, add_left_comm]
    · calc
        d y x z ≤ d y x a + d y a b + d y b z := triangle_four h hxy hay hby hzy
        _ ≤ t + d y a b + t := add_le_add (add_le_add hxa le_rfl) hbz
        _ = d y a b + 2 * t := by simp [two_mul, add_comm, add_left_comm]
  rcases hull_close h hxy hzy hd hp with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact aux a b hay hby ha hb
  · simpa [h.symmetry y b a hby hay] using aux b a hby hay hb ha

private lemma hull_subset
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {y x z : I}
    (hxy : x ≠ y) (hzy : z ≠ y) (hd : 4 * t < d y x z) :
    Hull d t x z ⊆ Hull d t x y := by
  have ht : 2 * t ≤ 4 * t := by gcongr; norm_num
  rintro ⟨a, b⟩ hp
  obtain ⟨hay, hby⟩ := hull_avoids h hxy hzy (ht.trans_lt hd) hp
  refine ⟨hp.1, Or.inr (Or.inr ⟨hay, hby, ?_⟩)⟩
  exact cut_mul (hull_bounds h hxy hzy (ht.trans_lt hd) hp).2 (by norm_num; exact hd)

private noncomputable def modified
    {I : Type*}
    (d : I → I → I → ℝ≥0∞) (t : ℝ≥0∞)
    (y x z : I) : ℝ≥0∞ := by
  classical
  exact if x ≠ z ∧ 2 * t < d y x z then
    ⨆ p : Hull d t x z, d y p.val.1 p.val.2
  else 2 * t

private lemma modified_bounds
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {y x z : I}
    (hxy : x ≠ y) (hzy : z ≠ y) :
    d y x z ≤ modified d t y x z ∧ modified d t y x z ≤ d y x z + 2 * t := by
  classical
  unfold modified
  split_ifs with hc
  · constructor
    · exact le_iSup_of_le ⟨(x, z), hull_self x z⟩ le_rfl
    · exact iSup_le fun p => (hull_bounds h hxy hzy hc.2 p.property).1
  · constructor
    · by_cases hxz : x = z
      · subst z
        exact (h.diagonal y x hxy).trans (by simp [two_mul])
      · exact le_of_not_gt (fun hh => hc ⟨hxz, hh⟩)
    · exact le_add_left le_rfl

private lemma modified_symmetry
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {y x z : I}
    (hxy : x ≠ y) (hzy : z ≠ y) : modified d t y x z = modified d t y z x := by
  classical
  unfold modified
  rw [h.symmetry y z x hzy hxy, hull_swap z x]
  simp only [ne_comm]

private lemma modified_large
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {y x z : I}
    (hxy : x ≠ y) (hzy : z ≠ y) {n : ℕ}
    (hn : ((n : ℝ≥0∞) + 2) * t < modified d t y x z) :
    (n : ℝ≥0∞) * t < d y x z :=
  cut_mul (modified_bounds h hxy hzy).2 hn

private lemma modified_sup
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {y x z : I}
    (hxy : x ≠ y) (hd : 2 * t < d y x z) :
    modified d t y x z = ⨆ p : Hull d t x z, d y p.val.1 p.val.2 := by
  have hxz : x ≠ z := by
    intro he
    subst z
    exact (not_lt_of_ge ((h.diagonal y x hxy).trans (by simp [two_mul]))) hd
  exact ite_eq_left ⟨hxz, hd⟩

private lemma preinsert
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {x y z w : I}
    (hxy : x ≠ y) (hzy : z ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hzw : z ≠ w) (_hxz : x ≠ z)
    (hy : 5 * t < modified d t y x z) (hw : 7 * t < modified d t w y z) :
    modified d t y x z ≤ modified d t y x w := by
  have hy' : 3 * t < d y x z := modified_large h hxy hzy (by norm_num; exact hy)
  have hw' : 5 * t < d w y z := modified_large h hyw hzw (by norm_num; exact hw)
  have h2 : t ≤ 5 * t := by
    calc
      t = 1 * t := (one_mul t).symm
      _ ≤ 5 * t := mul_le_mul' (by norm_num) le_rfl
  have hywz : d y w z ≤ t := h.behrstock w y z hyw hzw hzy.symm (h2.trans_lt hw')
  have hyxw : 2 * t < d y x w := by
    exact cut (h.triangle y x w z hxy hyw.symm hzy)
      (by convert hy' using 1; have hh := (add_mul (2 : ℝ≥0∞) 1 t).symm; norm_num at hh; exact hh) hywz
  have ht2 : t ≤ 2 * t := by simp [two_mul]
  have hwxy : d w x y ≤ t := other_behrstock h hxy hyw.symm hxw (ht2.trans_lt hyxw)
  have hwxz : 4 * t < d w x z := by
    have := h.triangle w y x z hyw hxw hzw
    rw [h.symmetry w y x hyw hxw, add_comm] at this
    exact cut this (by convert hw' using 1; have hh := (add_mul (4 : ℝ≥0∞) 1 t).symm; norm_num at hh; exact hh) hwxy
  have hh := hull_subset h hxw hzw hwxz
  have h23 : 2 * t ≤ 3 * t := by gcongr; norm_num
  rw [modified_sup h hxy (h23.trans_lt hy'), modified_sup h hxy hyxw]
  exact iSup_le fun p => le_iSup_of_le ⟨p.val, hh p.property⟩ le_rfl

private lemma scale_mono
    {t : ℝ≥0∞}
    {m n : ℕ} (hmn : m ≤ n) : (m : ℝ≥0∞) * t ≤ (n : ℝ≥0∞) * t :=
  mul_le_mul' (by exact_mod_cast hmn) le_rfl

private lemma scale_add
    {t : ℝ≥0∞}
    (m n : ℕ) : ((m + n : ℕ) : ℝ≥0∞) * t =
    (m : ℝ≥0∞) * t + (n : ℝ≥0∞) * t := by
  rw [Nat.cast_add, add_mul]

private lemma seq_close
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) (n : ℕ) (f : ℕ → I)
    (hn : 0 < n)
    (hi : ∀ i j, i ≤ n → j ≤ n → f i = f j → i = j)
    (hl : ∀ i, 0 < i → i < n → 2 * t < d (f i) (f (i - 1)) (f (i + 1))) :
    d (f n) (f 0) (f (n - 1)) ≤ t := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n
      simp only [Nat.zero_add]
      apply h.diagonal
      intro hh
      have := hi 0 1 (by omega) (by omega) hh
      omega
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hf0n : f 0 ≠ f n := by
        intro he
        have := hi 0 n (by omega) (by omega) he
        omega
      have hf1n : f (n + 1) ≠ f n := by
        intro he
        have := hi (n + 1) n (by omega) (by omega) he
        omega
      have hf0n1 : f 0 ≠ f (n + 1) := by
        intro he
        have := hi 0 (n + 1) (by omega) (by omega) he
        omega
      have hprev : f (n - 1) ≠ f n := by
        intro he
        have := hi (n - 1) n (by omega) (by omega) he
        omega
      have hh : d (f n) (f 0) (f (n - 1)) ≤ t :=
        ih hn (fun i j hi' hj' => hi i j (by omega) (by omega))
          (fun i hi' hj' => hl i hi' (by omega))
      have hd : t < d (f n) (f 0) (f (n + 1)) := by
        have ht := h.triangle (f n) (f (n - 1)) (f 0) (f (n + 1)) hprev hf0n hf1n
        rw [h.symmetry (f n) (f (n - 1)) (f 0) hprev hf0n] at ht
        exact cut (ht.trans_eq (add_comm _ _)) (by simpa [two_mul] using hl n hn (by omega)) hh
      simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
        other_behrstock h hf0n hf1n hf0n1 hd

private lemma seq_close_interval
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {n : ℕ} {f : ℕ → I}
    (hi : ∀ i j, i ≤ n → j ≤ n → f i = f j → i = j)
    (hl : ∀ i, 0 < i → i < n → 2 * t < d (f i) (f (i - 1)) (f (i + 1)))
    {i j : ℕ} (hij : i < j) (hjn : j ≤ n) :
    d (f j) (f i) (f (j - 1)) ≤ t := by
  have hh := seq_close h (j - i) (fun k => f (i + k)) (by omega)
    (fun a b ha hb he => by
      have := hi (i + a) (i + b) (by omega) (by omega) he
      omega)
    (fun a ha hb => by
      have ht := hl (i + a) (by omega) (by omega)
      have e1 : i + a - 1 = i + (a - 1) := by omega
      have e2 : i + a + 1 = i + (a + 1) := by omega
      simpa only [e1, e2] using ht)
  have e1 : i + (j - i) = j := by omega
  have e2 : i + (j - i - 1) = j - 1 := by omega
  simpa only [e1, e2, Nat.add_zero] using hh

private lemma seq_close_start
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {n : ℕ} {f : ℕ → I}
    (hi : ∀ i j, i ≤ n → j ≤ n → f i = f j → i = j)
    (hl : ∀ i, 0 < i → i < n → 2 * t < d (f i) (f (i - 1)) (f (i + 1)))
    {i j : ℕ} (hij : i < j) (hjn : j ≤ n) :
    d (f i) (f j) (f (i + 1)) ≤ t := by
  have hh := seq_close h (j - i) (fun k => f (j - k)) (by omega)
    (fun a b ha hb he => by
      have := hi (j - a) (j - b) (by omega) (by omega) he
      omega)
    (fun a ha hb => by
      have ht := hl (j - a) (by omega) (by omega)
      have e1 : j - a - 1 = j - (a + 1) := by omega
      have e2 : j - a + 1 = j - (a - 1) := by omega
      rw [e1, e2] at ht
      rw [h.symmetry (f (j - a)) (f (j - (a - 1))) (f (j - (a + 1)))
        (by intro he; have := hi (j - (a - 1)) (j - a) (by omega) (by omega) he; omega)
        (by intro he; have := hi (j - (a + 1)) (j - a) (by omega) (by omega) he; omega)]
      exact ht)
  have e1 : j - (j - i) = i := by omega
  have e2 : j - (j - i - 1) = i + 1 := by omega
  simpa only [e1, e2, Nat.sub_zero] using hh

private structure ForcePath
    {I : Type*}
    (d : I → I → I → ℝ≥0∞) (t : ℝ≥0∞) (x z : I) where
  len : ℕ
  pos : 0 < len
  v : ℕ → I
  first : v 0 = x
  last : v len = z
  inj : ∀ i j, i ≤ len → j ≤ len → v i = v j → i = j
  turn : ∀ i, 0 < i → i < len → 7 * t < modified d t (v i) (v (i - 1)) (v (i + 1))

namespace ForcePath


private lemma ne
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {x : I} {z : I} (p : ForcePath d t x z)
    {i j : ℕ} (hi : i ≤ p.len) (hj : j ≤ p.len) (hij : i ≠ j) : p.v i ≠ p.v j := by
  intro he
  exact hij (p.inj i j hi hj he)

private lemma raw
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {x : I} {z : I} (p : ForcePath d t x z)
    (h : ProjectionAxioms d t) {i : ℕ} (hi : 0 < i) (hn : i < p.len) :
    5 * t < d (p.v i) (p.v (i - 1)) (p.v (i + 1)) := by
  exact modified_large h
    (p.ne (by omega) (by omega) (by omega))
    (p.ne (by omega) (by omega) (by omega))
    (by norm_num; exact p.turn i hi hn)

private lemma raw_two
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {x : I} {z : I} (p : ForcePath d t x z)
    (h : ProjectionAxioms d t) {i : ℕ} (hi : 0 < i) (hn : i < p.len) :
    2 * t < d (p.v i) (p.v (i - 1)) (p.v (i + 1)) :=
  (scale_mono (by omega : 2 ≤ 5)).trans_lt (p.raw h hi hn)

private lemma end_close
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {x : I} {z : I} (p : ForcePath d t x z)
    (h : ProjectionAxioms d t) {i j : ℕ} (hij : i < j) (hjn : j ≤ p.len) :
    d (p.v j) (p.v i) (p.v (j - 1)) ≤ t :=
  seq_close_interval h p.inj (fun _ => p.raw_two h) hij hjn

private lemma start_close
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {x : I} {z : I} (p : ForcePath d t x z)
    (h : ProjectionAxioms d t) {i j : ℕ} (hij : i < j) (hjn : j ≤ p.len) :
    d (p.v i) (p.v j) (p.v (i + 1)) ≤ t :=
  seq_close_start h p.inj (fun _ => p.raw_two h) hij hjn

private lemma global_large
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {x : I} {z : I} (p : ForcePath d t x z)
    (h : ProjectionAxioms d t) {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hkn : k ≤ p.len) :
    3 * t < d (p.v j) (p.v i) (p.v k) := by
  have ha := p.end_close h hij (by omega)
  have hb := p.start_close h hjk hkn
  have hni : p.v i ≠ p.v j := p.ne (by omega) (by omega) (by omega)
  have hnk : p.v k ≠ p.v j := p.ne hkn (by omega) (by omega)
  have hprev : p.v (j - 1) ≠ p.v j := p.ne (by omega) (by omega) (by omega)
  have hnext : p.v (j + 1) ≠ p.v j := p.ne (by omega) (by omega) (by omega)
  rw [h.symmetry (p.v j) (p.v i) (p.v (j - 1)) hni hprev] at ha
  have ht : d (p.v j) (p.v (j - 1)) (p.v (j + 1)) ≤ d (p.v j) (p.v i) (p.v k) + 2 * t := by
    calc
      _ ≤ d (p.v j) (p.v (j - 1)) (p.v i) + d (p.v j) (p.v i) (p.v k) +
          d (p.v j) (p.v k) (p.v (j + 1)) := triangle_four h hprev hni hnk hnext
      _ ≤ t + d (p.v j) (p.v i) (p.v k) + t := add_le_add (add_le_add ha le_rfl) hb
      _ = _ := by simp [two_mul, add_comm, add_assoc]
  exact cut_mul ht (by norm_num; exact p.raw h (by omega) (by omega))

private lemma forward_small
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {x : I} {z : I} (p : ForcePath d t x z)
    (h : ProjectionAxioms d t) {i j k : ℕ}
    (hij : i < j) (hik : i < k) (hjn : j ≤ p.len) (hkn : k ≤ p.len) :
    d (p.v i) (p.v j) (p.v k) ≤ 2 * t := by
  have hji : p.v j ≠ p.v i := p.ne hjn (by omega) (by omega)
  have hki : p.v k ≠ p.v i := p.ne hkn (by omega) (by omega)
  have hnext : p.v (i + 1) ≠ p.v i := p.ne (by omega) (by omega) (by omega)
  have hj := p.start_close h hij hjn
  have hk := p.start_close h hik hkn
  rw [h.symmetry (p.v i) (p.v k) (p.v (i + 1)) hki hnext] at hk
  exact (h.triangle (p.v i) (p.v j) (p.v (i + 1)) (p.v k) hji hnext hki).trans
    (by simpa [two_mul] using add_le_add hj hk)

private noncomputable def direct
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (x z : I) (hxz : x ≠ z) : ForcePath d t x z where
  len := 1
  pos := Nat.zero_lt_one
  v := fun i => if i = 0 then x else z
  first := by simp
  last := by simp
  inj := by
    intro i j hi hj he
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · exact (hxz (by simpa [hi0, hj0] using he)).elim
    · exact (hxz (by simpa [hi0, hj0] using he.symm)).elim
    · omega
  turn := by intro i hi hj; omega

private lemma backward_small
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {x : I} {z : I} (p : ForcePath d t x z)
    (h : ProjectionAxioms d t) {i j k : ℕ}
    (hji : j < i) (hki : k < i) (hin : i ≤ p.len) :
    d (p.v i) (p.v j) (p.v k) ≤ 2 * t := by
  have hji' : p.v j ≠ p.v i := p.ne (by omega) hin (by omega)
  have hki' : p.v k ≠ p.v i := p.ne (by omega) hin (by omega)
  have hprev : p.v (i - 1) ≠ p.v i := p.ne (by omega) hin (by omega)
  have hj := p.end_close h hji hin
  have hk := p.end_close h hki hin
  rw [h.symmetry (p.v i) (p.v k) (p.v (i - 1)) hki' hprev] at hk
  exact (h.triangle (p.v i) (p.v j) (p.v (i - 1)) (p.v k) hji' hprev hki').trans
    (by simpa [two_mul] using add_le_add hj hk)

private lemma insertion_fresh
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {x : I} {z : I} (p : ForcePath d t x z)
    (h : ProjectionAxioms d t) {i : ℕ} (hi : i < p.len) {w : I}
    (hwi : w ≠ p.v i) (hwi1 : w ≠ p.v (i + 1))
    (hw : 7 * t < modified d t w (p.v i) (p.v (i + 1))) :
    ∀ j, j ≤ p.len → w ≠ p.v j := by
  have hr : 5 * t < d w (p.v i) (p.v (i + 1)) :=
    modified_large h hwi.symm hwi1.symm (by norm_num; exact hw)
  intro j hj he
  subst w
  by_cases hji : j = i
  · exact hwi (congrArg p.v hji)
  by_cases hji1 : j = i + 1
  · exact hwi1 (congrArg p.v hji1)
  have hsmall : d (p.v j) (p.v i) (p.v (i + 1)) ≤ 2 * t := by
    by_cases hjlt : j < i
    · exact p.forward_small h hjlt (by omega) (by omega) (by omega)
    · exact p.backward_small h (by omega) (by omega) hj
  exact (not_lt_of_ge (hsmall.trans (scale_mono (by omega : 2 ≤ 5)))) hr

private noncomputable def insert
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {x : I} {z : I} (p : ForcePath d t x z)
    (h : ProjectionAxioms d t) (i : ℕ) (hi : i < p.len) (w : I)
    (hwi : w ≠ p.v i) (hwi1 : w ≠ p.v (i + 1))
    (hw : 7 * t < modified d t w (p.v i) (p.v (i + 1))) : ForcePath d t x z := by
  classical
  let f : ℕ → I := fun j => if j ≤ i then p.v j else if j = i + 1 then w else p.v (j - 1)
  have before (j : ℕ) (hj : j ≤ i) : f j = p.v j := by simp [f, hj]
  have middle : f (i + 1) = w := by simp [f]
  have after (j : ℕ) (hj : i + 1 < j) : f j = p.v (j - 1) := by
    simp [f, show ¬ j ≤ i by omega, show j ≠ i + 1 by omega]
  have fresh := p.insertion_fresh h hi hwi hwi1 hw
  refine ⟨p.len + 1, by omega, f, ?_, ?_, ?_, ?_⟩
  · exact (before 0 (by omega)).trans p.first
  · exact (after (p.len + 1) (by omega)).trans (by simpa using p.last)
  · intro a b ha hb he
    by_cases ha0 : a ≤ i
    · rw [before a ha0] at he
      by_cases hb0 : b ≤ i
      · rw [before b hb0] at he
        exact p.inj a b (by omega) (by omega) he
      · by_cases hb1 : b = i + 1
        · rw [hb1, middle] at he
          exact (fresh a (by omega) he.symm).elim
        · rw [after b (by omega)] at he
          have := p.inj a (b - 1) (by omega) (by omega) he
          omega
    · by_cases ha1 : a = i + 1
      · rw [ha1, middle] at he
        by_cases hb0 : b ≤ i
        · rw [before b hb0] at he
          exact (fresh b (by omega) he).elim
        · by_cases hb1 : b = i + 1
          · omega
          · rw [after b (by omega)] at he
            exact (fresh (b - 1) (by omega) he).elim
      · rw [after a (by omega)] at he
        by_cases hb0 : b ≤ i
        · rw [before b hb0] at he
          have := p.inj (a - 1) b (by omega) (by omega) he
          omega
        · by_cases hb1 : b = i + 1
          · rw [hb1, middle] at he
            exact (fresh (a - 1) (by omega) he.symm).elim
          · rw [after b (by omega)] at he
            have := p.inj (a - 1) (b - 1) (by omega) (by omega) he
            omega
  · intro j hj hjn
    by_cases hj0 : j < i
    · rw [before j (by omega), before (j - 1) (by omega), before (j + 1) (by omega)]
      exact p.turn j hj (by omega)
    by_cases hji : j = i
    · subst j
      rw [before i le_rfl, before (i - 1) (by omega), middle]
      apply (p.turn i hj hi).trans_le
      apply preinsert h
        (p.ne (by omega) (by omega) (by omega))
        (p.ne (by omega) (by omega) (by omega))
        (fresh (i - 1) (by omega)).symm hwi.symm hwi1.symm
        (p.ne (by omega) (by omega) (by omega))
        ((scale_mono (by omega : 5 ≤ 7)).trans_lt (p.turn i hj hi)) hw
    by_cases hji1 : j = i + 1
    · subst j
      rw [middle, before (i + 1 - 1) (by omega), after (i + 1 + 1) (by omega)]
      simpa using hw
    by_cases hji2 : j = i + 2
    · subst j
      have hj' : 0 < i + 1 := by omega
      have hi' : i + 1 < p.len := by omega
      have e1 : i + 2 - 1 = i + 1 := by omega
      have e2 : i + 2 + 1 - 1 = i + 2 := by omega
      rw [after (i + 2) (by omega), e1, middle, after (i + 2 + 1) (by omega), e2]
      rw [modified_symmetry h hwi1 (p.ne (by omega) (by omega) (by omega))]
      have hold : 7 * t < modified d t (p.v (i + 1)) (p.v (i + 2)) (p.v i) := by
        rw [modified_symmetry h (p.ne (by omega) (by omega) (by omega))
          (p.ne (by omega) (by omega) (by omega))]
        simpa using p.turn (i + 1) hj' hi'
      apply hold.trans_le
      apply preinsert h
        (p.ne (by omega) (by omega) (by omega))
        (p.ne (by omega) (by omega) (by omega))
        (fresh (i + 2) (by omega)).symm hwi1.symm hwi.symm
        (p.ne (by omega) (by omega) (by omega))
        ((scale_mono (by omega : 5 ≤ 7)).trans_lt hold)
      rwa [modified_symmetry h hwi1.symm hwi.symm]
    · rw [after j (by omega), after (j - 1) (by omega), after (j + 1) (by omega)]
      have e : j + 1 - 1 = j - 1 + 1 := by omega
      rw [e]
      exact p.turn (j - 1) (by omega) (by omega)

end ForcePath

private def Terminal
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    {x z : I} (p : ForcePath d t x z) : Prop :=
  ∀ i, i < p.len → ∀ w, w ≠ p.v i → w ≠ p.v (i + 1) →
    modified d t w (p.v i) (p.v (i + 1)) ≤ 7 * t

set_option linter.style.haveILetI false in
private lemma path_length_bound
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) (x z : I) :
    ∃ b : ℕ, ∀ p : ForcePath d t x z, p.len ≤ b := by
  classical
  let s : Set I := insert x (insert z {y | y ≠ x ∧ y ≠ z ∧ t < d y x z})
  have hs : s.Finite := (h.finite x z).insert z |>.insert x
  letI := hs.fintype
  refine ⟨Fintype.card s, fun p => ?_⟩
  have mem (i : Fin (p.len + 1)) : p.v i.val ∈ s := by
    by_cases hi : i.val = 0
    · simp [s, hi, p.first]
    by_cases hin : i.val = p.len
    · simp [s, hin, p.last]
    have hix : p.v i.val ≠ x := by
      simpa only [p.first] using p.ne (i := i.val) (j := 0) (by omega) (by omega) hi
    have hiz : p.v i.val ≠ z := by
      simpa only [p.last] using p.ne (i := i.val) (j := p.len) (by omega) le_rfl hin
    have hg : 3 * t < d (p.v i.val) x z := by
      simpa only [p.first, p.last] using
        p.global_large h (i := 0) (j := i.val) (k := p.len) (by omega) (by omega) le_rfl
    have ht : t ≤ 3 * t := by
      simpa using (scale_mono (t := t) (by omega : 1 ≤ 3))
    exact Or.inr (Or.inr ⟨hix, hiz, ht.trans_lt hg⟩)
  let f : Fin (p.len + 1) → s := fun i => ⟨p.v i, mem i⟩
  have hf : Function.Injective f := by
    intro i j he
    apply Fin.ext
    exact p.inj i j (by omega) (by omega) (congrArg Subtype.val he)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hc
  omega

private lemma exists_terminal
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {x z : I}
    (p : ForcePath d t x z) : ∃ q : ForcePath d t x z, Terminal q := by
  classical
  obtain ⟨b, hb⟩ := path_length_bound h x z
  let s : Set ℕ := {n | ∃ q : ForcePath d t x z, q.len = n}
  have hs : s.Finite := (Set.finite_le_nat b).subset (by rintro n ⟨q, rfl⟩; exact hb q)
  obtain ⟨n, hn, hmax⟩ := hs.exists_maximal ⟨p.len, p, rfl⟩
  obtain ⟨q, rfl⟩ := hn
  refine ⟨q, ?_⟩
  intro i hi w hw hw'
  by_contra hh
  have hh' := lt_of_not_ge hh
  let q' := q.insert h i hi w hw hw' hh'
  have hlen : q'.len = q.len + 1 := rfl
  have hq' : q'.len ∈ s := ⟨q', rfl⟩
  have := hmax hq' (by omega)
  omega

private lemma exists_terminal_last
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {x z : I}
    (p : ForcePath d t x z)
    (hp : ∀ w, w ≠ p.v (p.len - 1) → w ≠ z →
      modified d t w (p.v (p.len - 1)) z ≤ 7 * t) :
    ∃ q : ForcePath d t x z, Terminal q ∧ q.v (q.len - 1) = p.v (p.len - 1) := by
  classical
  obtain ⟨b, hb⟩ := path_length_bound h x z
  let s : Set ℕ := {n | ∃ q : ForcePath d t x z,
    q.len = n ∧ q.v (q.len - 1) = p.v (p.len - 1)}
  have hs : s.Finite := (Set.finite_le_nat b).subset (by
    rintro n ⟨q, rfl, hq⟩
    exact hb q)
  obtain ⟨n, hn, hmax⟩ := hs.exists_maximal ⟨p.len, p, rfl, rfl⟩
  obtain ⟨q, rfl, hq⟩ := hn
  refine ⟨q, ?_, hq⟩
  intro i hi w hw hw'
  by_contra hh
  have hh' := lt_of_not_ge hh
  have hil : i + 1 < q.len := by
    by_contra hn
    have ei : i = q.len - 1 := by omega
    have ei' : i + 1 = q.len := by omega
    have hbad := hp w (by simpa [← hq, ← ei] using hw)
      (by simpa [ei', q.last] using hw')
    have hbad' : modified d t w (q.v i) (q.v (i + 1)) ≤ 7 * t := by
      have ee : q.v (i + 1) = z := (congrArg q.v ei').trans q.last
      rw [ee]
      simpa only [ei, hq] using hbad
    exact (not_lt_of_ge hbad') hh'
  let q' := q.insert h i hi w hw hw' hh'
  have hlen : q'.len = q.len + 1 := rfl
  have hval : q'.v (q'.len - 1) = p.v (p.len - 1) := by
    change (if q.len + 1 - 1 ≤ i then q.v (q.len + 1 - 1)
      else if q.len + 1 - 1 = i + 1 then w else q.v (q.len + 1 - 1 - 1)) = _
    simp only [Nat.add_sub_cancel, show ¬q.len ≤ i by omega,
      show q.len ≠ i + 1 by omega, ↓reduceIte]
    exact hq
  have hq' : q'.len ∈ s := ⟨q', rfl, hval⟩
  have := hmax hq' (by omega)
  omega

private lemma crosses (P : ℕ → Prop) (Q : ℕ → Prop) (n : ℕ)
    (_h0 : P 0) (hn : Q n) (hd : ∀ i, i ≤ n → P i ∨ Q i) :
    Q 0 ∨ ∃ i, i < n ∧ P i ∧ Q (i + 1) := by
  induction n with
  | zero => exact Or.inl hn
  | succ n ih =>
    rcases hd n (by omega) with hp | hq
    · exact Or.inr ⟨n, by omega, hp, hn⟩
    · rcases ih hq (fun i hi => hd i (by omega)) with hh | ⟨i, hi, hp, hq⟩
      · exact Or.inl hh
      · exact Or.inr ⟨i, by omega, hp, hq⟩

private lemma bounded_image
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {x z : I}
    (p : ForcePath d t x z) (hp : Terminal p) {w : I}
    (hwx : w ≠ x) (hwz : w ≠ z) (hw : 9 * t < d w x z) :
    ∃ i, 0 < i ∧ i < p.len ∧ p.v i = w := by
  classical
  by_contra hn
  have fresh : ∀ i, i ≤ p.len → p.v i ≠ w := by
    intro i hi he
    by_cases hi0 : i = 0
    · exact hwx (he ▸ hi0 ▸ p.first)
    by_cases hin : i = p.len
    · exact hwz (he ▸ hin ▸ p.last)
    exact hn ⟨i, by omega, by omega, he⟩
  let P : ℕ → Prop := fun i => d w x (p.v i) ≤ t
  let Q : ℕ → Prop := fun i => d w z (p.v i) ≤ t
  have h0 : P 0 := by dsimp [P]; rw [p.first]; exact h.diagonal w x hwx.symm
  have hz : Q p.len := by dsimp [Q]; rw [p.last]; exact h.diagonal w z hwz.symm
  have hd : ∀ i, i ≤ p.len → P i ∨ Q i := by
    intro i hi
    by_cases hi0 : i = 0
    · exact Or.inl (hi0 ▸ h0)
    by_cases hin : i = p.len
    · exact Or.inr (hin ▸ hz)
    by_cases hqi : Q i
    · exact Or.inr hqi
    left
    have hlarge : t < d w z (p.v i) := lt_of_not_ge hqi
    have hiz : p.v i ≠ z := by
      simpa only [p.last] using p.ne (i := i) (j := p.len) hi le_rfl hin
    have hix : p.v i ≠ x := by
      simpa only [p.first] using p.ne (i := i) (j := 0) hi (by omega) hi0
    have hs : d (p.v i) w z ≤ t := by
      rw [h.symmetry (p.v i) w z (fresh i hi).symm hiz.symm]
      exact other_behrstock h hwz.symm (fresh i hi) hiz.symm hlarge
    have hg : 3 * t < d (p.v i) x z := by
      simpa only [p.first, p.last] using
        p.global_large h (i := 0) (j := i) (k := p.len) (by omega) (by omega) le_rfl
    have hg2 : 2 * t < d (p.v i) x z := (scale_mono (by omega : 2 ≤ 3)).trans_lt hg
    have hxw : t < d (p.v i) x w := cut
      (h.triangle (p.v i) x w z hix.symm (fresh i hi).symm hiz.symm)
      (by simpa [two_mul] using hg2) hs
    exact other_behrstock h hix.symm (fresh i hi).symm hwx.symm hxw
  rcases crosses P Q p.len h0 hz hd with hh | ⟨i, hi, hpi, hqi⟩
  · have hsmall : d w x z ≤ t := by
      dsimp [Q] at hh
      rw [p.first, h.symmetry w z x hwz.symm hwx.symm] at hh
      exact hh
    have ht : t ≤ 9 * t := by simpa using scale_mono (t := t) (by omega : 1 ≤ 9)
    exact (not_lt_of_ge (hsmall.trans ht)) hw
  · have htri : d w x z ≤ d w (p.v i) (p.v (i + 1)) + 2 * t := by
      have hqs : d w (p.v (i + 1)) z ≤ t := by
        rw [h.symmetry w (p.v (i + 1)) z (fresh (i + 1) (by omega)) hwz.symm]
        exact hqi
      calc
        _ ≤ d w x (p.v i) + d w (p.v i) (p.v (i + 1)) + d w (p.v (i + 1)) z :=
          triangle_four h hwx.symm (fresh i (by omega)) (fresh (i + 1) (by omega)) hwz.symm
        _ ≤ t + d w (p.v i) (p.v (i + 1)) + t := add_le_add (add_le_add hpi le_rfl) hqs
        _ = _ := by simp [two_mul, add_comm, add_assoc]
    have hh : 7 * t < d w (p.v i) (p.v (i + 1)) := cut_mul htri (by norm_num; exact hw)
    have hm := (modified_bounds h (fresh i (by omega)) (fresh (i + 1) (by omega))).1
    exact (not_lt_of_ge (hp i hi w (fresh i (by omega)).symm (fresh (i + 1) (by omega)).symm))
      (hh.trans_le hm)

namespace ForcePath


private def suffix
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {x : I} {z : I} (p : ForcePath d t x z)
    (i : ℕ) (hi : i < p.len) : ForcePath d t (p.v i) z where
  len := p.len - i
  pos := by omega
  v := fun j => p.v (i + j)
  first := by simp
  last := by simpa only [Nat.add_sub_of_le (Nat.le_of_lt hi)] using p.last
  inj := by
    intro a b ha hb he
    have := p.inj (i + a) (i + b) (by omega) (by omega) he
    omega
  turn := by
    intro j hj hjn
    have e1 : i + (j - 1) = i + j - 1 := by omega
    have e2 : i + (j + 1) = i + j + 1 := by omega
    simpa only [e1, e2] using p.turn (i + j) (by omega) (by omega)

private lemma suffix_terminal
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {x : I} {z : I} (p : ForcePath d t x z)
    (hp : Terminal p) (i : ℕ) (hi : i < p.len) :
    Terminal (p.suffix i hi) := by
  intro j hj w hw hw'
  have hh := hp (i + j) (by change j < p.len - i at hj; omega) w hw
    (by simpa [suffix, Nat.add_assoc] using hw')
  simpa [suffix, Nat.add_assoc] using hh

private lemma prepend_fresh
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {y : I} {z : I}
    (h : ProjectionAxioms d t) (p : ForcePath d t y z) (x : I)
    (hxy : x ≠ y) (_hxz : x ≠ z) (hd : 8 * t < d y x z) :
    ∀ j, j ≤ p.len → x ≠ p.v j := by
  intro j hj he
  by_cases hj0 : j = 0
  · exact hxy (he.trans (hj0 ▸ p.first))
  have ht := p.forward_small h (i := 0) (j := j) (k := p.len)
    (by omega) p.pos hj le_rfl
  have ht' : d y x z ≤ 2 * t := by simpa only [p.first, p.last, ← he] using ht
  exact (not_lt_of_ge (ht'.trans (scale_mono (by omega : 2 ≤ 8)))) hd

private noncomputable def prepend
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {y : I} {z : I}
    (h : ProjectionAxioms d t) (p : ForcePath d t y z) (x : I)
    (hxy : x ≠ y) (hxz : x ≠ z) (hd : 8 * t < d y x z) : ForcePath d t x z := by
  classical
  let f : ℕ → I := fun j => if j = 0 then x else p.v (j - 1)
  have before : f 0 = x := by simp [f]
  have after (j : ℕ) (hj : 0 < j) : f j = p.v (j - 1) := by simp [f, Nat.ne_of_gt hj]
  have fresh := p.prepend_fresh h x hxy hxz hd
  refine ⟨p.len + 1, by omega, f, before, ?_, ?_, ?_⟩
  · simpa [after (p.len + 1) (by omega)] using p.last
  · intro a b ha hb he
    by_cases ha0 : a = 0
    · by_cases hb0 : b = 0
      · omega
      · rw [ha0, before, after b (by omega)] at he
        exact (fresh (b - 1) (by omega) he).elim
    · by_cases hb0 : b = 0
      · rw [hb0, before, after a (by omega)] at he
        exact (fresh (a - 1) (by omega) he.symm).elim
      · rw [after a (by omega), after b (by omega)] at he
        have := p.inj (a - 1) (b - 1) (by omega) (by omega) he
        omega
  · intro j hj hjn
    by_cases hj1 : j = 1
    · subst j
      have hy1 : p.v 1 ≠ y := by
        simpa only [p.first] using p.ne (i := 1) (j := 0) (by have := p.pos; omega) (by omega) (by omega)
      have hyz : z ≠ y := by
        simpa only [p.first, p.last] using p.ne (i := p.len) (j := 0) le_rfl (by omega) (by have := p.pos; omega)
      have hs : d y (p.v 1) z ≤ t := by
        have hs' := p.start_close h (i := 0) (j := p.len) p.pos le_rfl
        simpa only [p.first, p.last, zero_add, h.symmetry y z (p.v 1) hyz hy1] using hs'
      have hl : 7 * t < d y x (p.v 1) := by
        apply cut (h.triangle y x (p.v 1) z hxy hy1 hyz) _ hs
        have he := scale_add (t := t) 7 1
        norm_num at he
        rwa [← he]
      simp only [show (1 : ℕ) ≠ 0 from Nat.one_ne_zero, f, ↓reduceIte,
        Nat.sub_self, p.first, show (1 : ℕ) + 1 - 1 = 1 from rfl]
      exact hl.trans_le (modified_bounds h hxy hy1).1
    · rw [after j hj, after (j - 1) (by omega), after (j + 1) (by omega)]
      have he : j + 1 - 1 = j - 1 + 1 := by omega
      rw [he]
      exact p.turn (j - 1) (by omega) (by omega)

end ForcePath

private def Penultimate
    {I : Type*}
    (d : I → I → I → ℝ≥0∞) (t : ℝ≥0∞) (z x : I) : Set I :=
  {w | ∃ p : ForcePath d t x z, Terminal p ∧ p.v (p.len - 1) = w}

private lemma penultimate_nonempty
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {x z : I} (hxz : x ≠ z) :
    (Penultimate d t z x).Nonempty := by
  obtain ⟨p, hp⟩ := exists_terminal h (ForcePath.direct x z hxz)
  exact ⟨p.v (p.len - 1), p, hp, rfl⟩

private lemma penultimate_avoids
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    {x z w : I} (hw : w ∈ Penultimate d t z x) : w ≠ z := by
  obtain ⟨p, hp, rfl⟩ := hw
  simpa only [p.last] using
    p.ne (i := p.len - 1) (j := p.len) (by omega) le_rfl (by have := p.pos; omega)

private lemma penultimate_close
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {x z w : I}
    (hw : w ∈ Penultimate d t z x) : d z x w ≤ t := by
  obtain ⟨p, hp, rfl⟩ := hw
  simpa only [p.first, p.last] using p.end_close h p.pos le_rfl

private lemma penultimate_stable
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {x y z : I}
    (hxy : x ≠ y) (hzy : z ≠ y) (hxz : x ≠ z) (hd : 9 * t < d y x z) :
    Penultimate d t z x = Penultimate d t z y := by
  apply Set.Subset.antisymm
  · rintro w ⟨p, hp, hw⟩
    obtain ⟨i, hi, hin, hy⟩ := bounded_image h p hp hxy.symm hzy.symm hd
    let q := p.suffix i hin
    have hq : Terminal q := p.suffix_terminal hp i hin
    have he : q.v (q.len - 1) = w := by
      change p.v (i + (p.len - i - 1)) = w
      have e : i + (p.len - i - 1) = p.len - 1 := by omega
      rwa [e]
    exact hy ▸ ⟨q, hq, he⟩
  · rintro w ⟨p, hp, hw⟩
    let q := p.prepend h x hxy hxz ((scale_mono (by omega : 8 ≤ 9)).trans_lt hd)
    have he : q.v (q.len - 1) = w := by
      change (if p.len + 1 - 1 = 0 then x else p.v (p.len + 1 - 1 - 1)) = w
      simp only [Nat.add_sub_cancel, show p.len ≠ 0 from Nat.ne_of_gt p.pos, ↓reduceIte]
      exact hw
    have hl : ∀ a, a ≠ q.v (q.len - 1) → a ≠ z →
        modified d t a (q.v (q.len - 1)) z ≤ 7 * t := by
      intro a ha haz
      have hh := hp (p.len - 1) (by have := p.pos; omega) a
        (by simpa only [he, ← hw] using ha) (by simpa only [Nat.sub_add_cancel p.pos, p.last] using haz)
      simpa only [he, hw, Nat.sub_add_cancel p.pos, p.last] using hh
    obtain ⟨q', hq', he'⟩ := exists_terminal_last h q hl
    exact ⟨q', hq', he'.trans he⟩

private noncomputable def newDistance
    {I : Type*}
    (d : I → I → I → ℝ≥0∞) (t : ℝ≥0∞)
    (y x z : I) : ℝ≥0∞ :=
  ⨆ a : {a // a ∈ Penultimate d t y x ∪ Penultimate d t y z},
    ⨆ b : {b // b ∈ Penultimate d t y x ∪ Penultimate d t y z}, d y a.val b.val

private lemma same_side
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {y x a b : I} (hxy : x ≠ y)
    (ha : a ∈ Penultimate d t y x) (hb : b ∈ Penultimate d t y x) : d y a b ≤ 2 * t := by
  have hax : d y a x ≤ t := by
    rw [h.symmetry y a x (penultimate_avoids ha) hxy]
    exact penultimate_close h ha
  have hxb := penultimate_close h hb
  exact (h.triangle y a x b (penultimate_avoids ha) hxy (penultimate_avoids hb)).trans
    (by simpa [two_mul] using add_le_add hax hxb)

private lemma new_bounds
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {y x z : I} (hxy : x ≠ y) (hzy : z ≠ y) :
    d y x z ≤ newDistance d t y x z + 2 * t ∧
      newDistance d t y x z ≤ d y x z + 2 * t := by
  have estimate (a b : I) (ha : a ∈ Penultimate d t y x) (hb : b ∈ Penultimate d t y z) :
      d y a b ≤ d y x z + 2 * t ∧ d y x z ≤ d y a b + 2 * t := by
    have hay := penultimate_avoids ha
    have hby := penultimate_avoids hb
    have hxa := penultimate_close h ha
    have hzb := penultimate_close h hb
    have hax : d y a x ≤ t := by rwa [h.symmetry y a x hay hxy]
    have hbz : d y b z ≤ t := by rwa [h.symmetry y b z hby hzy]
    constructor
    · calc
        _ ≤ d y a x + d y x z + d y z b := triangle_four h hay hxy hzy hby
        _ ≤ t + d y x z + t := add_le_add (add_le_add hax le_rfl) hzb
        _ = _ := by simp [two_mul, add_comm, add_left_comm]
    · calc
        _ ≤ d y x a + d y a b + d y b z := triangle_four h hxy hay hby hzy
        _ ≤ t + d y a b + t := add_le_add (add_le_add hxa le_rfl) hbz
        _ = _ := by simp [two_mul, add_comm, add_left_comm]
  constructor
  · obtain ⟨a, ha⟩ := penultimate_nonempty h hxy
    obtain ⟨b, hb⟩ := penultimate_nonempty h hzy
    exact (estimate a b ha hb).2.trans (add_le_add
      (le_iSup_of_le ⟨a, Or.inl ha⟩ (le_iSup_of_le ⟨b, Or.inr hb⟩ le_rfl)) le_rfl)
  · refine iSup_le fun a => iSup_le fun b => ?_
    rcases a.property with ha | ha <;> rcases b.property with hb | hb
    · exact (same_side h hxy ha hb).trans (le_add_left le_rfl)
    · exact (estimate a b ha hb).1
    · rw [h.symmetry y a b (penultimate_avoids ha) (penultimate_avoids hb)]
      exact (estimate b a hb ha).1
    · exact (same_side h hzy ha hb).trans (le_add_left le_rfl)

private lemma nd_bound
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    {y x z a b : I}
    (ha : a ∈ Penultimate d t y x ∪ Penultimate d t y z)
    (hb : b ∈ Penultimate d t y x ∪ Penultimate d t y z) :
    d y a b ≤ newDistance d t y x z :=
  le_iSup_of_le ⟨a, ha⟩ (le_iSup_of_le ⟨b, hb⟩ le_rfl)

private lemma new_strong
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) : StrongProjectionAxioms (newDistance d t) (11 * t) := by
  constructor
  · intro y x z hxy hzy
    unfold newDistance
    rw [Set.union_comm]
  · intro y x z w hxy hzy hwy
    obtain ⟨b, hb⟩ := penultimate_nonempty h hzy
    refine iSup_le fun a => iSup_le fun c => ?_
    rcases a.property with ha | ha <;> rcases c.property with hc | hc
    · exact (nd_bound (Or.inl ha) (Or.inl hc)).trans (le_add_right le_rfl)
    · exact (h.triangle y a b c (penultimate_avoids ha)
        (penultimate_avoids hb) (penultimate_avoids hc)).trans
        (add_le_add (nd_bound (Or.inl ha) (Or.inr hb)) (nd_bound (Or.inl hb) (Or.inr hc)))
    · rw [h.symmetry y a c (penultimate_avoids ha) (penultimate_avoids hc)]
      exact (h.triangle y c b a (penultimate_avoids hc)
        (penultimate_avoids hb) (penultimate_avoids ha)).trans
        (add_le_add (nd_bound (Or.inl hc) (Or.inr hb)) (nd_bound (Or.inl hb) (Or.inr ha)))
    · exact (nd_bound (Or.inr ha) (Or.inr hc)).trans (le_add_left le_rfl)
  · intro y x z hxy hzy hxz hd w hw
    have hraw : 9 * t < d y x z := cut_mul (new_bounds h hxy hzy).2 (by norm_num; exact hd)
    unfold newDistance
    rw [penultimate_stable h hxy hzy hxz hraw]
  · intro y x hxy
    have hh := (new_bounds h hxy hxy).2.trans (add_le_add (h.diagonal y x hxy) le_rfl)
    have he : t + 2 * t = 3 * t := by have he := scale_add (t := t) 1 2; norm_num at he; exact he.symm
    exact (hh.trans_eq he).trans (scale_mono (by omega : 3 ≤ 11))
  · intro x z
    apply (h.finite x z).subset
    rintro y ⟨hyx, hyz, hd⟩
    have hraw : 9 * t < d y x z := cut_mul (new_bounds h hyx.symm hyz.symm).2 (by norm_num; exact hd)
    have ht : t ≤ 9 * t := by simpa using scale_mono (t := t) (by omega : 1 ≤ 9)
    exact ⟨hyx, hyz, ht.trans_lt hraw⟩

private lemma between_equiv
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (e : I ≃ I)
    (he : ∀ y x z, x ≠ y → z ≠ y → d (e y) (e x) (e z) = d y x z)
    (a x b : I) : Between d t (e a) (e x) (e b) ↔ Between d t a x b := by
  unfold Between
  simp only [e.injective.eq_iff, ne_eq]
  constructor
  · rintro (hh | hh | ⟨ha, hb, hh⟩)
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr ⟨ha, hb, by rwa [he x a b ha hb] at hh⟩)
  · rintro (hh | hh | ⟨ha, hb, hh⟩)
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr ⟨ha, hb, by rwa [he x a b ha hb]⟩)

private lemma equiv_inverse
    {I : Type*} {d : I → I → I → ℝ≥0∞}
    (e : I ≃ I)
    (he : ∀ y x z, x ≠ y → z ≠ y → d (e y) (e x) (e z) = d y x z) :
    ∀ y x z, x ≠ y → z ≠ y → d (e.symm y) (e.symm x) (e.symm z) = d y x z := by
  intro y x z hx hz
  have hh := he (e.symm y) (e.symm x) (e.symm z)
    (fun hh => hx (e.symm.injective hh)) (fun hh => hz (e.symm.injective hh))
  simpa only [e.apply_symm_apply] using hh.symm

private lemma modified_equiv
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) (e : I ≃ I)
    (he : ∀ y x z, x ≠ y → z ≠ y → d (e y) (e x) (e z) = d y x z)
    {y x z : I} (hxy : x ≠ y) (hzy : z ≠ y) :
    modified d t (e y) (e x) (e z) = modified d t y x z := by
  classical
  unfold modified
  rw [he y x z hxy hzy]
  simp only [e.injective.ne_iff]
  split_ifs with hc
  · apply le_antisymm
    · refine iSup_le fun p => ?_
      let a := e.symm p.val.1
      let b := e.symm p.val.2
      have hpa : (a, b) ∈ Hull d t x z := by
        refine ⟨?_, ?_⟩
        · apply (between_equiv e he a x b).mp
          simpa only [a, b, e.apply_symm_apply] using p.property.1
        · apply (between_equiv e he a z b).mp
          simpa only [a, b, e.apply_symm_apply] using p.property.2
      have hne := hull_avoids h hxy hzy hc.2 hpa
      have hh := he y a b hne.1 hne.2
      have hh' : d (e y) p.val.1 p.val.2 = d y a b := by
        simpa only [a, b, e.apply_symm_apply] using hh
      rw [hh']
      exact le_iSup_of_le ⟨(a, b), hpa⟩ le_rfl
    · refine iSup_le fun p => ?_
      have hpa : (e p.val.1, e p.val.2) ∈ Hull d t (e x) (e z) :=
        ⟨(between_equiv e he _ _ _).mpr p.property.1,
         (between_equiv e he _ _ _).mpr p.property.2⟩
      have hne := hull_avoids h hxy hzy hc.2 p.property
      have hh := he y p.val.1 p.val.2 hne.1 hne.2
      rw [← hh]
      exact le_iSup_of_le ⟨(e p.val.1, e p.val.2), hpa⟩ le_rfl
  · rfl

namespace ForcePath


private def map
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {x : I} {z : I}
    (h : ProjectionAxioms d t) (e : I ≃ I)
    (he : ∀ y x z, x ≠ y → z ≠ y → d (e y) (e x) (e z) = d y x z)
    (p : ForcePath d t x z) : ForcePath d t (e x) (e z) where
  len := p.len
  pos := p.pos
  v := fun i => e (p.v i)
  first := congrArg e p.first
  last := congrArg e p.last
  inj := fun i j hi hj hh => p.inj i j hi hj (e.injective hh)
  turn := by
    intro i hi hj
    rw [modified_equiv h e he (p.ne (by omega) (by omega) (by omega))
      (p.ne (by omega) (by omega) (by omega))]
    exact p.turn i hi hj

private lemma map_terminal
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {x : I} {z : I}
    (h : ProjectionAxioms d t) (e : I ≃ I)
    (he : ∀ y x z, x ≠ y → z ≠ y → d (e y) (e x) (e z) = d y x z)
    (p : ForcePath d t x z) (hp : Terminal p) : Terminal (p.map h e he) := by
  intro i hi w hw hw'
  obtain ⟨a, rfl⟩ := e.surjective w
  change modified d t (e a) (e (p.v i)) (e (p.v (i + 1))) ≤ 7 * t
  have ha : a ≠ p.v i := fun hh => hw (congrArg e hh)
  have ha' : a ≠ p.v (i + 1) := fun hh => hw' (congrArg e hh)
  rw [modified_equiv h e he ha.symm ha'.symm]
  exact hp i hi a ha ha'

end ForcePath

private lemma penultimate_equiv
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) (e : I ≃ I)
    (he : ∀ y x z, x ≠ y → z ≠ y → d (e y) (e x) (e z) = d y x z)
    (x z : I) : e '' Penultimate d t z x = Penultimate d t (e z) (e x) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨w, ⟨p, hp, hw⟩, rfl⟩
    exact ⟨p.map h e he, p.map_terminal h e he hp, congrArg e hw⟩
  · rintro w ⟨p, hp, hw⟩
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    have hq := p.map_terminal h e.symm (equiv_inverse e he) hp
    have hq' : (p.map h e.symm (equiv_inverse e he)).v (p.len - 1) = e.symm w :=
      congrArg e.symm hw
    have hh : e.symm w ∈ Penultimate d t (e.symm (e z)) (e.symm (e x)) :=
      ⟨p.map h e.symm (equiv_inverse e he), hq, hq'⟩
    simpa only [e.symm_apply_apply] using hh


private def newProjection
    {I : Type*} {Y : I → Type*}
    (π : ∀ y, I → Set (Y y)) (d : I → I → I → ℝ≥0∞)
    (t : ℝ≥0∞) (y x : I) : Set (Y y) := ⋃ a ∈ Penultimate d t y x, π y a

private lemma new_projection_diameter
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {Y : I → Type*} [∀ y, MetricSpace (Y y)]
    (_h : ProjectionAxioms d t) (π : ∀ y, I → Set (Y y))
    (hπ : ∀ y x z, x ≠ y → z ≠ y → d y x z = Metric.ediam (π y x ∪ π y z))
    {y x z : I} (_hxy : x ≠ y) (_hzy : z ≠ y) :
    newDistance d t y x z = Metric.ediam (newProjection π d t y x ∪ newProjection π d t y z) := by
  have avoid {a : I} (ha : a ∈ Penultimate d t y x ∪ Penultimate d t y z) : a ≠ y := by
    rcases ha with ha | ha <;> exact penultimate_avoids ha
  have mem {u : Y y} : u ∈ newProjection π d t y x ∪ newProjection π d t y z ↔
      ∃ a ∈ Penultimate d t y x ∪ Penultimate d t y z, u ∈ π y a := by
    simp only [newProjection, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨a, ha, hu⟩ | ⟨a, ha, hu⟩)
      · exact ⟨a, Or.inl ha, hu⟩
      · exact ⟨a, Or.inr ha, hu⟩
    · rintro ⟨a, ha|ha, hu⟩
      · exact Or.inl ⟨a, ha, hu⟩
      · exact Or.inr ⟨a, ha, hu⟩
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun b => ?_
    rw [hπ y a b (avoid a.property) (avoid b.property)]
    apply Metric.ediam_mono
    intro u hu
    apply mem.mpr
    rcases hu with hu | hu
    · exact ⟨a, a.property, hu⟩
    · exact ⟨b, b.property, hu⟩
  · apply Metric.ediam_le
    intro u hu v hv
    obtain ⟨a, ha, hu⟩ := mem.mp hu
    obtain ⟨b, hb, hv⟩ := mem.mp hv
    have hh : EDist.edist u v ≤ d y a b := by
      rw [hπ y a b (avoid ha) (avoid hb)]
      exact Metric.edist_le_ediam_of_mem (Or.inl hu) (Or.inr hv)
    exact hh.trans (nd_bound ha hb)

private lemma new_projection_near
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {Y : I → Type*} [∀ y, MetricSpace (Y y)]
    (h : ProjectionAxioms d t) (π : ∀ y, I → Set (Y y))
    (hπ : ∀ y x z, x ≠ y → z ≠ y → d y x z = Metric.ediam (π y x ∪ π y z))
    {y x : I} (hxy : x ≠ y) (hne : (π y x).Nonempty) :
    newProjection π d t y x ⊆ {u | Metric.infEDist u (π y x) ≤ t} := by
  intro u hu
  obtain ⟨a, hu⟩ := Set.mem_iUnion.mp hu
  obtain ⟨ha, hu⟩ := Set.mem_iUnion.mp hu
  obtain ⟨v, hv⟩ := hne
  have hd := penultimate_close h ha
  rw [hπ y x a hxy (penultimate_avoids ha)] at hd
  have hh : EDist.edist u v ≤ Metric.ediam (π y x ∪ π y a) :=
    Metric.edist_le_ediam_of_mem (Or.inr hu) (Or.inl hv)
  exact (Metric.infEDist_le_edist_of_mem (x := u) hv).trans (hh.trans hd)

private lemma new_projection_equiv
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {Y : I → Type*} [∀ y, MetricSpace (Y y)]
    (h : ProjectionAxioms d t) (π : ∀ y, I → Set (Y y))
    (hπ : ∀ y x z, x ≠ y → z ≠ y → d y x z = Metric.ediam (π y x ∪ π y z))
    (e : I ≃ I) (F : ∀ y, Y y ≃ᵢ Y (e y))
    (he : ∀ y x, x ≠ y → F y '' π y x = π (e y) (e x))
    {y x : I} (_hxy : x ≠ y) :
    F y '' newProjection π d t y x = newProjection π d t (e y) (e x) := by
  have hd : ∀ y x z, x ≠ y → z ≠ y → d (e y) (e x) (e z) = d y x z := by
    intro y x z hx hz
    rw [hπ (e y) (e x) (e z) (fun hh => hx (e.injective hh)) (fun hh => hz (e.injective hh)),
      ← he y x hx, ← he y z hz, ← Set.image_union, (F y).ediam_image,
      hπ y x z hx hz]
  unfold newProjection
  rw [Set.image_iUnion]
  simp only [Set.image_iUnion]
  apply Set.Subset.antisymm
  · intro u hu
    obtain ⟨a, hu⟩ := Set.mem_iUnion.mp hu
    obtain ⟨ha, hu⟩ := Set.mem_iUnion.mp hu
    have ha' : e a ∈ Penultimate d t (e y) (e x) := by
      rw [← penultimate_equiv h e hd x y]
      exact ⟨a, ha, rfl⟩
    exact Set.mem_iUnion.mpr ⟨e a, Set.mem_iUnion.mpr ⟨ha', by rwa [← he y a (penultimate_avoids ha)]⟩⟩
  · intro u hu
    obtain ⟨b, hu⟩ := Set.mem_iUnion.mp hu
    obtain ⟨hb, hu⟩ := Set.mem_iUnion.mp hu
    rw [← penultimate_equiv h e hd x y] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, by rwa [he y a (penultimate_avoids ha)]⟩⟩

end Reconstruction

namespace Reconstruction.StrongGeometry


private lemma triples
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) {y x z : I}
    (hxy : x ≠ y) (hzy : z ≠ y) (hxz : x ≠ z) (hd : t < d y x z) :
    d z x y ≤ t := by
  rw [h.strong y x z hxy hzy hxz hd y hzy.symm]
  exact h.diagonal z y hzy.symm

private lemma weak
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) : ProjectionAxioms d t where
  diagonal := h.diagonal
  behrstock := by
    intro y x z hxy hzy hxz hd
    rw [h.symmetry x y z hxy.symm hxz.symm]
    apply triples h hzy hxy hxz.symm
    rwa [h.symmetry y z x hzy hxy]
  finite := h.finite
  symmetry := h.symmetry
  triangle := h.triangle

private lemma large_finite
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : t ≤ K) (x z : I) :
    (largeProjections d K x z).Finite :=
  (h.finite x z).subset (fun _ hy => ⟨hy.1, hy.2.1, hK.trans_lt hy.2.2⟩)

private lemma large_reverse
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (x z : I) :
    largeProjections d K x z = largeProjections d K z x := by
  ext y
  constructor
  · rintro ⟨hyx, hyz, hd⟩
    exact ⟨hyz, hyx, by rwa [h.symmetry y z x hyz.symm hyx.symm]⟩
  · rintro ⟨hyz, hyx, hd⟩
    exact ⟨hyx, hyz, by rwa [h.symmetry y x z hyx.symm hyz.symm]⟩

private lemma large_self
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : t ≤ K) (x : I) :
    largeProjections d K x x = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact (not_lt_of_ge ((h.diagonal y x hy.1.symm).trans hK)) hy.2.2

private lemma edge_iff
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (x z : I) :
    (projectionGraph d K).Adj x z ↔ x ≠ z ∧ largeProjections d K x z = ∅ := by
  simp only [projectionGraph, SimpleGraph.fromRel_adj, ← large_reverse h x z, or_self]

private lemma threshold
    {t : ℝ≥0∞} {K : ℝ≥0∞}
    (hK : 2 * t ≤ K) : t ≤ K := by
  have hh : t ≤ 2 * t := by simp [two_mul]
  exact hh.trans hK

private lemma order_pair
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) {x z a b : I}
    (ha : a ∈ largeProjections d K x z) (hb : b ∈ largeProjections d K x z)
    (hab : a ≠ b) :
    (t < d a x b ↔ d b x a ≤ t) ∧
    (t < d a x b ↔ t < d b a z) ∧
    (t < d a x b → d b a z = d b x z ∧ d a x b = d a x z) := by
  have ahigh : 2 * t < d a x z := hK.trans_lt ha.2.2
  have bhigh : 2 * t < d b x z := hK.trans_lt hb.2.2
  have first : t < d a x b → d b x a ≤ t :=
    triples h ha.1.symm hab.symm hb.1.symm
  have second : d b x a ≤ t → t < d b a z := by
    intro hh
    exact cut ((h.triangle b x a z hb.1.symm hab hb.2.1.symm).trans_eq (add_comm _ _))
      (by simpa [two_mul] using bhigh) hh
  have third : t < d b a z → d a b z ≤ t := by
    intro hh
    exact (weak h).behrstock b a z hab hb.2.1.symm ha.2.1 hh
  have fourth : d a b z ≤ t → t < d a x b := by
    intro hh
    exact cut (h.triangle a x b z ha.1.symm hab.symm ha.2.1.symm)
      (by simpa [two_mul] using ahigh) hh
  refine ⟨⟨first, fun hh => fourth (third (second hh))⟩,
    ⟨fun hh => second (first hh), fun hh => fourth (third hh)⟩, ?_⟩
  intro hh
  have hh' := second (first hh)
  constructor
  · exact (h.strong a x b ha.1.symm hab.symm hb.1.symm hh z hb.2.1.symm).symm
  · have eq := h.strong b z a hb.2.1.symm hab ha.2.1.symm
      (by rwa [h.symmetry b z a hb.2.1.symm hab]) x ha.1.symm
    rw [h.symmetry a z x ha.2.1.symm ha.1.symm,
      h.symmetry a b x hab.symm ha.1.symm] at eq
    exact eq.symm

private def Before
    {I : Type*}
    (d : I → I → I → ℝ≥0∞) (t : ℝ≥0∞) (x : I) (a b : I) : Prop :=
  a ≠ b ∧ t < d a x b

private lemma before_total
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) {x z a b : I}
    (ha : a ∈ largeProjections d K x z) (hb : b ∈ largeProjections d K x z) :
    Before d t x a b ∨ a = b ∨ Before d t x b a := by
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  have hab : a ≠ b := hab
  by_cases hh : t < d a x b
  · exact Or.inl ⟨hab, hh⟩
  · exact Or.inr (Or.inr ⟨hab.symm, (order_pair h hK hb ha hab.symm).1.mpr (le_of_not_gt hh)⟩)

private lemma before_asymm
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) {x z a b : I}
    (ha : a ∈ largeProjections d K x z) (hb : b ∈ largeProjections d K x z)
    (hab : Before d t x a b) : ¬ Before d t x b a := by
  intro hba
  exact (not_lt_of_ge ((order_pair h hK ha hb hab.1).1.mp hab.2)) hba.2

private lemma before_trans
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) {x z a b c : I}
    (ha : a ∈ largeProjections d K x z) (hb : b ∈ largeProjections d K x z)
    (hc : c ∈ largeProjections d K x z)
    (hab : Before d t x a b) (hbc : Before d t x b c) : Before d t x a c := by
  have hac : a ≠ c := by
    intro he
    subst c
    exact before_asymm h hK ha hb hab hbc
  have hbax : d b a c = d b x c :=
    (h.strong a x b ha.1.symm hab.1.symm hb.1.symm hab.2 c hbc.1.symm).symm
  have hbac : t < d b a c := hbax ▸ hbc.2
  have hca : d c a z = d c b z := h.strong b a c hab.1 hbc.1.symm hac hbac z hc.2.1.symm
  have hcb : d c b z = d c x z := ((order_pair h hK hb hc hbc.1).2.2 hbc.2).1
  have hh : t < d c a z := by rw [hca, hcb]; exact (threshold hK).trans_lt hc.2.2
  exact ⟨hac, (order_pair h hK ha hc hac).2.1.mpr hh⟩

@[instance_reducible] private noncomputable def largeOrder
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) (x z : I) :
    LinearOrder (largeProjections d K x z) := by
  classical
  let r : largeProjections d K x z → largeProjections d K x z → Prop :=
    fun a b => Before d t x a b
  letI : IsStrictTotalOrder (largeProjections d K x z) r := {
    irrefl := fun a hh => hh.1 rfl
    trans := fun a b c hab hbc => before_trans h hK a.property b.property c.property hab hbc
    trichotomous := fun a b hn hn' => by
      rcases before_total h hK a.property b.property with hh | hh | hh
      · exact (hn hh).elim
      · exact Subtype.ext hh
      · exact (hn' hh).elim }
  exact linearOrderOfSTO r

private lemma middle_subset
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K)
    {x z a w : I} (ha : a ∈ largeProjections d K x z)
    (hw : w ∈ largeProjections d K x a) : w ∈ largeProjections d K x z := by
  have hwa : w ≠ a := hw.2.1
  have hwx : w ≠ x := hw.1
  have hax : a ≠ x := ha.1
  have hza : z ≠ a := ha.2.1.symm
  have hwz : w ≠ z := by
    intro he
    subst w
    have hs := triples h ha.1.symm ha.2.1.symm hw.1.symm ((threshold hK).trans_lt ha.2.2)
    exact (not_lt_of_ge (hs.trans (threshold hK))) hw.2.2
  have hwa' : t < d w x a := (threshold hK).trans_lt hw.2.2
  have heq : d a x z = d a w z := h.strong w x a hwx.symm hwa.symm hax.symm hwa' z hza
  have hlarge : t < d a w z := heq ▸ (threshold hK).trans_lt ha.2.2
  have heq' := h.strong a z w hza hwa hwz.symm
    (by rwa [h.symmetry a z w hza hwa]) x hwx.symm
  rw [h.symmetry w z x hwz.symm hwx.symm, h.symmetry w a x hwa.symm hwx.symm] at heq'
  exact ⟨hwx, hwz, by rw [heq']; exact hw.2.2⟩

private lemma end_subset
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K)
    {x z a w : I} (ha : a ∈ largeProjections d K x z)
    (hw : w ∈ largeProjections d K a z) : w ∈ largeProjections d K x z := by
  rw [large_reverse h] at ha hw ⊢
  exact middle_subset h hK ha hw

private lemma middle_before
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (_h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K)
    {x z a w : I} (_ha : a ∈ largeProjections d K x z)
    (hw : w ∈ largeProjections d K x a) : Before d t x w a :=
  ⟨hw.2.1, (threshold hK).trans_lt hw.2.2⟩

private lemma before_middle
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K)
    {x z a w : I} (ha : a ∈ largeProjections d K x z)
    (hw : w ∈ largeProjections d K x z) (hwa : Before d t x w a) :
    w ∈ largeProjections d K x a :=
  ⟨hw.1, hwa.1, by rw [((order_pair h hK hw ha hwa.1).2.2 hwa.2).2]; exact hw.2.2⟩

set_option linter.style.haveILetI false in
private lemma connected_length
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) (x z : I) :
    ∃ p : (projectionGraph d K).Walk x z, p.length ≤ (largeProjections d K x z).ncard + 1 := by
  classical
  generalize hn : (largeProjections d K x z).ncard = n
  induction n using Nat.strong_induction_on generalizing x z with
  | ind n ih =>
    by_cases hxz : x = z
    · subst z
      exact ⟨.nil, by simp⟩
    by_cases he : largeProjections d K x z = ∅
    · exact ⟨((edge_iff h x z).mpr ⟨hxz, he⟩).toWalk, by simp⟩
    let s := largeProjections d K x z
    have hs : s.Finite := large_finite h (threshold hK) x z
    letI := largeOrder h hK x z
    letI := hs.fintype
    have hsne : Nonempty s := (Set.nonempty_iff_ne_empty.mpr he).to_subtype
    letI := hsne
    obtain ⟨a, ha⟩ := exists_min_image (Set.univ : Set s) id (Set.finite_univ) Set.univ_nonempty
    have hmin : ∀ b : s, a ≤ b := fun b => ha.2 b (Set.mem_univ b)
    have hxa : largeProjections d K x a = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      let b : s := ⟨w, middle_subset h hK a.property hw⟩
      have hba : b < a := middle_before h hK a.property hw
      exact (not_lt_of_ge (hmin b)) hba
    have hadj : (projectionGraph d K).Adj x a := (edge_iff h x a).mpr ⟨a.property.1.symm, hxa⟩
    have hsub : largeProjections d K a z ⊆ s := fun w hw => end_subset h hK a.property hw
    have hproper : largeProjections d K a z ⊂ s := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
      intro heq
      have hh : a.val ∈ largeProjections d K a z := by rw [heq]; exact a.property
      exact hh.1 rfl
    have hc : (largeProjections d K a z).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard hproper hs
    obtain ⟨q, hq⟩ := ih _ hc a z rfl
    refine ⟨q.cons hadj, ?_⟩
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma connected
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) :
    (projectionGraph d K).Preconnected := by
  intro x z
  obtain ⟨p, hp⟩ := connected_length h hK x z
  exact ⟨p⟩

private lemma distance_upper
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) (x z : I) :
    (projectionGraph d K).dist x z ≤ (largeProjections d K x z).ncard + 1 := by
  obtain ⟨p, hp⟩ := connected_length h hK x z
  exact (SimpleGraph.dist_le p).trans hp

private lemma edge_small
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) {x a z : I}
    (hxa : (projectionGraph d K).Adj x a) (hfar : 2 ≤ (projectionGraph d K).dist x z) :
    d z x a ≤ t := by
  have hxz : x ≠ z := by intro he; subst z; simp at hfar
  have haz : a ≠ z := by
    intro he
    subst a
    have hh := SimpleGraph.dist_eq_one_iff_adj.mpr hxa
    omega
  have hnot : largeProjections d K x z ≠ ∅ := by
    intro he
    have hh := SimpleGraph.dist_eq_one_iff_adj.mpr ((edge_iff h x z).mpr ⟨hxz, he⟩)
    omega
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hnot
  by_cases hay : a = y
  · subst a
    exact triples h hy.1.symm hy.2.1.symm hxz ((threshold hK).trans_lt hy.2.2)
  have hay : a ≠ y := hay
  have eq : d z x a = d z y a := h.strong y x z hy.1.symm hy.2.1.symm hxz
    ((threshold hK).trans_lt hy.2.2) a haz
  by_contra hh
  have hd : t < d z y a := eq ▸ lt_of_not_ge hh
  have eq' := h.strong z a y haz hy.2.1 hay
    (by rwa [h.symmetry z a y haz hy.2.1]) x hy.1.symm
  rw [h.symmetry y a x hay hy.1.symm, h.symmetry y z x hy.2.1.symm hy.1.symm] at eq'
  have hm : y ∈ largeProjections d K x a := ⟨hy.1, hay.symm, by rw [eq']; exact hy.2.2⟩
  exact (Set.notMem_empty y) (((edge_iff h x a).mp hxa).2 ▸ hm)

private def LastProjection
    {I : Type*}
    (d : I → I → I → ℝ≥0∞) (t : ℝ≥0∞) (x z a : I) : Prop :=
  a ∈ largeProjections d (3 * t) x z ∧
    ∀ b ∈ largeProjections d (3 * t) x z, b = a ∨ Before d t x b a

set_option linter.style.haveILetI false in
private lemma exists_last
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) {x z : I}
    (hne : (largeProjections d (3 * t) x z).Nonempty) : ∃ a, LastProjection d t x z a := by
  classical
  have hK : 2 * t ≤ 3 * t := scale_mono (by omega : 2 ≤ 3)
  let s := largeProjections d (3 * t) x z
  letI := largeOrder h hK x z
  letI := (large_finite h (threshold hK) x z).fintype
  letI : Nonempty s := hne.to_subtype
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image (Set.univ : Set s) id Set.finite_univ Set.univ_nonempty
  refine ⟨a, a.property, ?_⟩
  intro b hb
  have hh := hmax ⟨b, hb⟩ (Set.mem_univ _)
  rcases lt_or_eq_of_le hh with hh | hh
  · exact Or.inr hh
  · exact Or.inl (congrArg Subtype.val hh)

private lemma last_unique
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) {x z a b : I}
    (ha : LastProjection d t x z a) (hb : LastProjection d t x z b) : a = b := by
  rcases ha.2 b hb.1 with he | hba
  · exact he.symm
  rcases hb.2 a ha.1 with he | hab
  · exact he
  exact (before_asymm h (scale_mono (by omega : 2 ≤ 3)) ha.1 hb.1 hab hba).elim

private lemma last_adjacent
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 3 * t ≤ K) {x z a : I}
    (ha : LastProjection d t x z a) : (projectionGraph d K).Adj a z := by
  apply (edge_iff h a z).mpr
  refine ⟨ha.1.2.1, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro b hb
  have hb' : b ∈ largeProjections d (3 * t) a z := ⟨hb.1, hb.2.1, hK.trans_lt hb.2.2⟩
  have hb'' := end_subset h (scale_mono (by omega : 2 ≤ 3)) ha.1 hb'
  rcases ha.2 b hb'' with he | hba
  · exact hb.1 he
  have hh := (order_pair h (scale_mono (by omega : 2 ≤ 3)) hb'' ha.1 hba.1).1.mp hba.2
  have heq := ((order_pair h (scale_mono (by omega : 2 ≤ 3)) hb'' ha.1 hba.1).2.2 hba.2).2
  have hlarge : t < d b a z := (threshold (scale_mono (by omega : 2 ≤ 3))).trans_lt hb'.2.2
  have hs := triples h hb''.1.symm hba.1.symm ha.1.1.symm hba.2
  have hs' := (weak h).behrstock b a z hb.1.symm hb.2.1.symm ha.1.2.1 hlarge
  have hbig := (order_pair h (scale_mono (by omega : 2 ≤ 3)) hb'' ha.1 hba.1).2.1.mp hba.2
  exact (not_lt_of_ge hs') hbig

private lemma last_far
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 3 * t ≤ K) {x z : I}
    (hfar : 2 ≤ (projectionGraph d K).dist x z) : ∃ a, LastProjection d t x z a := by
  have hxz : x ≠ z := by intro he; subst z; simp at hfar
  have hne : (largeProjections d K x z).Nonempty := by
    by_contra hh
    have he := Set.not_nonempty_iff_eq_empty.mp hh
    have hd := SimpleGraph.dist_eq_one_iff_adj.mpr ((edge_iff h x z).mpr ⟨hxz, he⟩)
    omega
  obtain ⟨a, ha⟩ := hne
  exact exists_last h ⟨a, ha.1, ha.2.1, hK.trans_lt ha.2.2⟩

private lemma last_edge
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 3 * t ≤ K) {x x' z a b : I}
    (hx : (projectionGraph d K).Adj x x')
    (hfar : 3 ≤ (projectionGraph d K).dist x z)
    (hfar' : 3 ≤ (projectionGraph d K).dist x' z)
    (ha : LastProjection d t x z a) (hb : LastProjection d t x' z b) : a = b := by
  have hK2 : 2 * t ≤ K := (scale_mono (by omega : 2 ≤ 3)).trans hK
  have aux {x x' a : I} (hx : (projectionGraph d K).Adj x x')
      (hfar : 3 ≤ (projectionGraph d K).dist x z) (ha : LastProjection d t x z a) :
      a ∈ largeProjections d (2 * t) x' z := by
    have haz := last_adjacent h hK ha
    have hxa : 2 ≤ (projectionGraph d K).dist x a := by
      have ht := (connected h hK2 x a).dist_triangle_left z
      have hd := SimpleGraph.dist_eq_one_iff_adj.mpr haz
      omega
    have hax' : a ≠ x' := by
      intro he
      subst a
      have hh := SimpleGraph.dist_eq_one_iff_adj.mpr hx
      omega
    have hsmall := edge_small h hK2 hx hxa
    have hl : 2 * t < d a x' z := by
      apply cut ((h.triangle a x x' z ha.1.1.symm hax'.symm ha.1.2.1.symm).trans_eq (add_comm _ _)) _ hsmall
      have he := scale_add (t := t) 2 1
      norm_num at he
      rw [← he]
      exact ha.1.2.2
    exact ⟨hax', ha.1.2.1, hl⟩
  have ha' := aux hx hfar ha
  have hb' := aux hx.symm hfar' hb
  have ha2 : a ∈ largeProjections d (2 * t) x z :=
    ⟨ha.1.1, ha.1.2.1, (scale_mono (by omega : 2 ≤ 3)).trans_lt ha.1.2.2⟩
  have hb2 : b ∈ largeProjections d (2 * t) x' z :=
    ⟨hb.1.1, hb.1.2.1, (scale_mono (by omega : 2 ≤ 3)).trans_lt hb.1.2.2⟩
  have contra {x x' a b : I}
      (ha : LastProjection d t x z a) (hb : LastProjection d t x' z b)
      (ha' : a ∈ largeProjections d (2 * t) x' z) (hb' : b ∈ largeProjections d (2 * t) x z)
      (ha2 : a ∈ largeProjections d (2 * t) x z) (hb2 : b ∈ largeProjections d (2 * t) x' z)
      (hab : Before d t x a b) : False := by
    have hs : d a b z ≤ t := (weak h).behrstock b a z hab.1 hb'.2.1.symm ha.1.2.1
      ((order_pair h le_rfl ha2 hb' hab.1).2.1.mp hab.2)
    have hbax' : t < d a x' b := cut (h.triangle a x' b z ha'.1.symm hab.1.symm ha'.2.1.symm)
      (by simpa [two_mul] using ha'.2.2) hs
    have eq1 := ((order_pair h le_rfl ha2 hb' hab.1).2.2 hab.2).1
    have eq2 := ((order_pair h le_rfl ha' hb2 hab.1).2.2 hbax').1
    have hb3 : b ∈ largeProjections d (3 * t) x z := ⟨hb'.1, hb'.2.1, by
      rw [← eq1, eq2]; exact hb.1.2.2⟩
    rcases ha.2 b hb3 with he | hba
    · exact hab.1 he.symm
    · exact before_asymm h le_rfl ha2 hb' hab hba
  rcases before_total h le_rfl ha2 hb' with hab | he | hba
  · exact (contra ha hb ha' hb' ha2 hb2 hab).elim
  · exact he
  · have hba' : Before d t x' b a := by
      refine ⟨hba.1, ?_⟩
      have hs := (weak h).behrstock a b z hba.1 ha2.2.1.symm hb'.2.1
        ((order_pair h le_rfl hb' ha2 hba.1).2.1.mp hba.2)
      exact cut (h.triangle b x' a z hb2.1.symm hba.1.symm hb2.2.1.symm)
        (by simpa [two_mul] using hb2.2.2) hs
    exact (contra hb ha hb' ha' hb2 ha2 hba').elim

private lemma last_walk
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 3 * t ≤ K) {x x' z a b : I}
    (p : (projectionGraph d K).Walk x x')
    (hfar : ∀ v ∈ p.support, 3 ≤ (projectionGraph d K).dist v z)
    (ha : LastProjection d t x z a) (hb : LastProjection d t x' z b) : a = b := by
  induction p generalizing a with
  | nil => exact last_unique h ha hb
  | @cons x v w hx q ih =>
    obtain ⟨c, hc⟩ := last_far h hK (x := v) (z := z)
      (by have hh := hfar v (by simp [q.start_mem_support]); omega)
    exact (last_edge h hK hx (hfar x (by simp))
      (hfar v (by simp [q.start_mem_support])) ha hc).trans
      (ih (fun v hv => hfar v (by simp [hv])) hc hb)

private lemma transfer_prefix
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K)
    {x z a b y : I} (ha : a ∈ largeProjections d K x z)
    (hb : b ∈ largeProjections d K x z) (hab : Before d t x a b)
    (hyb : y ≠ b) (hd : t < d b x y) : a ∈ largeProjections d K x y := by
  have hya : y ≠ a := by
    intro he
    subst y
    exact (not_lt_of_ge ((order_pair h hK ha hb hab.1).1.mp hab.2)) hd
  have eq := h.strong a x b ha.1.symm hab.1.symm hb.1.symm hab.2 y hyb
  have hd' : t < d b a y := eq ▸ hd
  have eq' := h.strong b y a hyb hab.1 hya
    (by rwa [h.symmetry b y a hyb hab.1]) x ha.1.symm
  rw [h.symmetry a y x hya ha.1.symm, h.symmetry a b x hab.1.symm ha.1.symm] at eq'
  exact ⟨ha.1, hya.symm, by rw [eq', ((order_pair h hK ha hb hab.1).2.2 hab.2).2]; exact ha.2.2⟩

private lemma transfer_suffix
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K)
    {x z b c y : I} (hb : b ∈ largeProjections d K x z)
    (hc : c ∈ largeProjections d K x z) (hbc : Before d t x b c)
    (hyb : y ≠ b) (hd : t < d b y z) : c ∈ largeProjections d K y z := by
  have hb' : b ∈ largeProjections d K z x := by rwa [large_reverse h]
  have hc' : c ∈ largeProjections d K z x := by rwa [large_reverse h]
  have hcb : Before d t z c b := ⟨hbc.1.symm, by
    rw [h.symmetry c z b hc.2.1.symm hbc.1]
    exact (order_pair h hK hb hc hbc.1).2.1.mp hbc.2⟩
  rw [large_reverse h]
  exact transfer_prefix h hK hc' hb' hcb hyb (by simpa only [h.symmetry b z y hb.2.1.symm hyb] using hd)

private lemma no_three_missing
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K)
    {x z y a b c : I}
    (ha : a ∈ largeProjections d K x z) (hb : b ∈ largeProjections d K x z)
    (hc : c ∈ largeProjections d K x z)
    (hab : Before d t x a b) (hbc : Before d t x b c)
    (hnot : ∀ q ∈ ({a, b, c} : Set I), q ∉ largeProjections d K x y ∪ largeProjections d K y z) : False := by
  by_cases hyb : y = b
  · subst y
    exact hnot a (by simp) (Or.inl (before_middle h hK hb ha hab))
  have hyb : y ≠ b := hyb
  by_cases hd : t < d b x y
  · exact hnot a (by simp) (Or.inl (transfer_prefix h hK ha hb hab hyb hd))
  · have hd' : t < d b y z := cut
      ((h.triangle b x y z hb.1.symm hyb hb.2.1.symm).trans_eq (add_comm _ _))
      (by simpa [two_mul] using hK.trans_lt hb.2.2) (le_of_not_gt hd)
    exact hnot c (by simp) (Or.inr (transfer_suffix h hK hb hc hbc hyb hd'))

private lemma divide_bound
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) (x y z : I) :
    (largeProjections d K x z \ (largeProjections d K x y ∪ largeProjections d K y z)).ncard ≤ 2 := by
  classical
  let s := largeProjections d K x z \ (largeProjections d K x y ∪ largeProjections d K y z)
  have hs : s.Finite := (large_finite h (threshold hK) x z).sdiff
  by_contra hn
  have hn' : 2 < s.ncard := lt_of_not_ge hn
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard_iff hs).mp hn'
  have ordered (a b c : I) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
      (hab : Before d t x a b) (hbc : Before d t x b c) : False :=
    no_three_missing h hK ha.1 hb.1 hc.1 hab hbc (by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ha.2
      · exact hb.2
      · exact hc.2)
  rcases before_total h hK ha.1 hb.1 with hab' | he | hba
  · rcases before_total h hK hb.1 hc.1 with hbc' | he | hcb
    · exact ordered a b c ha hb hc hab' hbc'
    · exact hbc he
    · rcases before_total h hK ha.1 hc.1 with hac' | he | hca
      · exact ordered a c b ha hc hb hac' hcb
      · exact hac he
      · exact ordered c a b hc ha hb hca hab'
  · exact hab he
  · rcases before_total h hK ha.1 hc.1 with hac' | he | hca
    · exact ordered b a c hb ha hc hba hac'
    · exact hac he
    · rcases before_total h hK hb.1 hc.1 with hbc' | he | hcb
      · exact ordered b c a hb hc ha hbc' hca
      · exact hbc he
      · exact ordered c b a hc hb ha hcb hba

private lemma edge_difference
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) {x y : I}
    (hxy : (projectionGraph d K).Adj x y) (z : I) :
    (largeProjections d K z x \ largeProjections d K z y).ncard ≤ 2 := by
  have hh := divide_bound h hK z y x
  have he := ((edge_iff h y x).mp hxy.symm).2
  simpa only [he, Set.union_empty] using hh

private lemma difference_triangle {α : Type*} (s t u : Set α) (hs : s.Finite) (ht : t.Finite) :
    (s \ u).ncard ≤ (s \ t).ncard + (t \ u).ncard := by
  apply (Set.ncard_le_ncard (t := (s \ t) ∪ (t \ u)) _ (hs.sdiff.union ht.sdiff)).trans
    (Set.ncard_union_le _ _)
  intro a ha
  by_cases hat : a ∈ t
  · exact Or.inr ⟨hat, ha.2⟩
  · exact Or.inl ⟨ha.1, hat⟩

private lemma walk_difference
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) {x y : I}
    (p : (projectionGraph d K).Walk x y) (z : I) :
    (largeProjections d K z x \ largeProjections d K z y).ncard ≤ 2 * p.length := by
  induction p with
  | nil => simp
  | @cons x v y hx p ih =>
    have ht := difference_triangle (largeProjections d K z x) (largeProjections d K z v)
      (largeProjections d K z y) (large_finite h (threshold hK) z x) (large_finite h (threshold hK) z v)
    have he := edge_difference h hK hx z
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma distance_difference
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) (x y z : I) :
    (largeProjections d K z x \ largeProjections d K z y).ncard ≤ 2 * (projectionGraph d K).dist x y := by
  obtain ⟨p, hp⟩ := (connected h hK x y).exists_walk_length_eq_dist
  exact hp ▸ walk_difference h hK p z

private lemma card_distance
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) (x z : I) :
    (largeProjections d K x z).ncard ≤ 2 * (projectionGraph d K).dist x z := by
  have hh := distance_difference h hK z x x
  simpa only [large_self h (threshold hK), Set.sdiff_empty, SimpleGraph.dist_comm] using hh

private lemma prefix_set
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) {x z a : I}
    (ha : a ∈ largeProjections d K x z) :
    largeProjections d K x a = {b | b ∈ largeProjections d K x z ∧ Before d t x b a} := by
  ext b
  constructor
  · intro hb
    exact ⟨middle_subset h hK ha hb, middle_before h hK ha hb⟩
  · rintro ⟨hb, hba⟩
    exact before_middle h hK ha hb hba

private lemma prefix_card_lt
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) {x z a b : I}
    (ha : a ∈ largeProjections d K x z) (hb : b ∈ largeProjections d K x z)
    (hab : Before d t x a b) :
    (largeProjections d K x a).ncard < (largeProjections d K x b).ncard := by
  apply Set.ncard_lt_ncard _ (large_finite h (threshold hK) x b)
  apply Set.ssubset_iff_subset_ne.mpr
  constructor
  · intro c hc
    rw [prefix_set h hK hb]
    have hc' := (prefix_set h hK ha) ▸ hc
    exact ⟨hc'.1, before_trans h hK hc'.1 ha hb hc'.2 hab⟩
  · intro he
    have hab' := before_middle h hK hb ha hab
    have haa : a ∈ largeProjections d K x a := he ▸ hab'
    exact haa.2.1 rfl

private lemma maximal_decomposition
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K)
    {o x a : I} (ha : a ∈ largeProjections d K o x)
    (hm : ∀ b ∈ largeProjections d K o x, b = a ∨ Before d t o b a) :
    largeProjections d K o x = insert a (largeProjections d K o a) := by
  ext b
  constructor
  · intro hb
    rcases hm b hb with he | hba
    · exact Or.inl he
    · exact Or.inr (before_middle h hK ha hb hba)
  · rintro (rfl | hb)
    · exact ha
    · exact middle_subset h hK ha hb

set_option linter.style.haveILetI false in
private lemma maximal_exists
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) {o x : I}
    (hne : (largeProjections d K o x).Nonempty) :
    ∃ a ∈ largeProjections d K o x, ∀ b ∈ largeProjections d K o x, b = a ∨ Before d t o b a := by
  classical
  let s := largeProjections d K o x
  letI := largeOrder h hK o x
  letI := (large_finite h (threshold hK) o x).fintype
  letI : Nonempty s := hne.to_subtype
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image (Set.univ : Set s) id Set.finite_univ Set.univ_nonempty
  refine ⟨a, a.property, ?_⟩
  intro b hb
  rcases lt_or_eq_of_le (hmax ⟨b, hb⟩ (Set.mem_univ _)) with hh | hh
  · exact Or.inr hh
  · exact Or.inl (congrArg Subtype.val hh)

private noncomputable def height
    {I : Type*}
    (d : I → I → I → ℝ≥0∞) (K : ℝ≥0∞) (o x : I) : ℕ := by
  classical
  exact if x = o then 0 else (largeProjections d K o x).ncard + 1

private def Ancestor
    {I : Type*}
    (d : I → I → I → ℝ≥0∞) (K : ℝ≥0∞) (o a x : I) : Prop :=
  a = o ∨ a = x ∨ a ∈ largeProjections d K o x

private def RootTree
    {I : Type*}
    (d : I → I → I → ℝ≥0∞) (K : ℝ≥0∞) (o : I) : SimpleGraph I :=
  SimpleGraph.fromRel (fun a x => Ancestor d K o a x ∧ height d K o x = height d K o a + 1)

private lemma height_root
    {I : Type*} {d : I → I → I → ℝ≥0∞} {K : ℝ≥0∞}
    (o : I) : height d K o o = 0 := by simp [height]

private lemma height_nonroot
    {I : Type*} {d : I → I → I → ℝ≥0∞} {K : ℝ≥0∞}
    {o x : I} (hx : x ≠ o) : height d K o x = (largeProjections d K o x).ncard + 1 := by
  simp only [height, hx, ↓reduceIte]

private lemma height_positive
    {I : Type*} {d : I → I → I → ℝ≥0∞} {K : ℝ≥0∞}
    {o x : I} (hx : x ≠ o) : 0 < height d K o x := by
  rw [height_nonroot hx]
  omega

private lemma ancestor_height
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) {o a x : I}
    (ha : Ancestor d K o a x) : height d K o a ≤ height d K o x := by
  rcases ha with rfl | rfl | ha
  · simp [height_root]
  · rfl
  · have hx : x ≠ o := by
      intro he
      subst x
      exact (Set.notMem_empty a) ((large_self h (threshold hK) o) ▸ ha)
    rw [height_nonroot ha.1, height_nonroot hx]
    have hh := Set.ncard_le_ncard (fun w hw => middle_subset h hK ha hw)
      (large_finite h (threshold hK) o x)
    omega

private lemma ancestor_height_injective
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) {o a b x : I}
    (ha : Ancestor d K o a x) (hb : Ancestor d K o b x)
    (he : height d K o a = height d K o b) : a = b := by
  have root_eq (a : I) (he : height d K o a = 0) : a = o := by
    by_contra hn
    have hh := height_positive (d := d) (K := K) hn
    omega
  rcases ha with ha | ha | ha
  · subst a
    exact (root_eq b (by simpa [height_root] using he.symm)).symm
  · subst a
    rcases hb with rfl | rfl | hb
    · exact root_eq x (by simpa [height_root] using he)
    · rfl
    · have hx : x ≠ o := by
        intro hx
        subst x
        simp [height_root] at he
        exact (height_positive (d := d) (K := K) hb.1).ne' he.symm
      have hc : (largeProjections d K o b).ncard < (largeProjections d K o x).ncard := by
        apply Set.ncard_lt_ncard _ (large_finite h (threshold hK) o x)
        refine Set.ssubset_iff_subset_ne.mpr ⟨fun w hw => middle_subset h hK hb hw, ?_⟩
        intro hh
        have hh' : b ∈ largeProjections d K o b := hh ▸ hb
        exact hh'.2.1 rfl
      rw [height_nonroot hx, height_nonroot hb.1] at he
      omega
  · rcases hb with hb | hb | hb
    · subst b
      exact root_eq a (by simpa [height_root] using he)
    · subst b
      have hx : x ≠ o := by
        intro hx
        subst x
        exact (Set.notMem_empty a) ((large_self h (threshold hK) o) ▸ ha)
      have hc : (largeProjections d K o a).ncard < (largeProjections d K o x).ncard := by
        apply Set.ncard_lt_ncard _ (large_finite h (threshold hK) o x)
        refine Set.ssubset_iff_subset_ne.mpr ⟨fun w hw => middle_subset h hK ha hw, ?_⟩
        intro hh
        have hh' : a ∈ largeProjections d K o a := hh ▸ ha
        exact hh'.2.1 rfl
      rw [height_nonroot ha.1, height_nonroot hx] at he
      omega
    · rcases before_total h hK ha hb with hab | heq | hba
      · have hc := prefix_card_lt h hK ha hb hab
        rw [height_nonroot ha.1, height_nonroot hb.1] at he
        omega
      · exact heq
      · have hc := prefix_card_lt h hK hb ha hba
        rw [height_nonroot ha.1, height_nonroot hb.1] at he
        omega

private lemma parent_exists
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) {o x : I} (hx : x ≠ o) :
    ∃ a, Ancestor d K o a x ∧ height d K o x = height d K o a + 1 ∧
      (∀ b, Ancestor d K o b x → b ≠ x → Ancestor d K o b a) ∧
      (projectionGraph d K).Adj a x := by
  classical
  by_cases hs : largeProjections d K o x = ∅
  · refine ⟨o, Or.inl rfl, ?_, ?_, (edge_iff h o x).mpr ⟨hx.symm, hs⟩⟩
    · simp [height_nonroot hx, height_root, hs]
    · intro b hb hbx
      rcases hb with hb | hb | hb
      · exact Or.inl hb
      · exact (hbx hb).elim
      · exact (Set.notMem_empty b (hs ▸ hb)).elim
  · obtain ⟨a, ha, hm⟩ := maximal_exists h hK (Set.nonempty_iff_ne_empty.mpr hs)
    have hd := maximal_decomposition h hK ha hm
    have hno : a ∉ largeProjections d K o a := fun hh => hh.2.1 rfl
    have hcard := Set.ncard_insert_of_notMem hno (large_finite h (threshold hK) o a)
    refine ⟨a, Or.inr (Or.inr ha), ?_, ?_, ?_⟩
    · rw [height_nonroot hx, height_nonroot ha.1, hd, hcard]
    · intro b hb hbx
      rcases hb with hb | hb | hb
      · exact Or.inl hb
      · exact (hbx hb).elim
      · rw [hd] at hb
        exact Or.inr hb
    · apply (edge_iff h a x).mpr
      refine ⟨ha.2.1, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro b hb
      have hb' := end_subset h hK ha hb
      rcases hm b hb' with he | hba
      · exact hb.1 he
      have hab : Before d t o a b :=
        ⟨hb.1.symm, (order_pair h hK ha hb' hb.1.symm).2.1.mpr ((threshold hK).trans_lt hb.2.2)⟩
      exact before_asymm h hK ha hb' hab hba

set_option linter.style.haveILetI false in
private lemma root_tree_connected
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) (o : I) :
    (RootTree d K o).Connected := by
  letI : Nonempty I := ⟨o⟩
  have reach : ∀ x, (RootTree d K o).Reachable o x := by
    intro x
    generalize he : height d K o x = n
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_cases hx : x = o
      · subst x; exact .refl o
      obtain ⟨a, ha, heq, hanc, hadj⟩ := parent_exists h hK hx
      have hh : height d K o a < n := by omega
      have hax : a ≠ x := by intro eq; subst a; omega
      have hedge : (RootTree d K o).Adj a x := ⟨hax, Or.inl ⟨ha, heq⟩⟩
      exact (ih _ hh a rfl).trans hedge.reachable
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

private lemma root_tree_acyclic
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) (o : I) :
    (RootTree d K o).IsAcyclic := by
  classical
  intro x p hp
  obtain ⟨v, hv, hmax⟩ := Set.exists_max_image {v | v ∈ p.support}
    (height d K o) p.support.finite_toSet ⟨x, p.start_mem_support⟩
  let q := p.rotate v hv
  have hq : q.IsCycle := hp.rotate hv
  have hsnd : (RootTree d K o).Adj v q.snd := q.adj_snd hq.not_nil
  have hprev : (RootTree d K o).Adj v q.penultimate := (q.adj_penultimate hq.not_nil).symm
  have small (u : I) (hu : u ∈ q.support) : height d K o u ≤ height d K o v :=
    hmax u ((p.mem_support_rotate_iff v hv).mp hu)
  have pred (u : I) (hu : u ∈ q.support) (hvu : (RootTree d K o).Adj v u) :
      Ancestor d K o u v ∧ height d K o v = height d K o u + 1 := by
    rcases hvu.2 with hh | hh
    · have hh' := small u hu
      omega
    · exact hh
  have h1 := pred q.snd (q.getVert_mem_support 1) hsnd
  have h2 := pred q.penultimate (q.getVert_mem_support (q.length - 1)) hprev
  exact hq.snd_ne_penultimate (ancestor_height_injective h hK h1.1 h2.1 (by omega))

private lemma root_tree_subgraph
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) (o : I) :
    RootTree d K o ≤ projectionGraph d K := by
  intro x y hxy
  have aux {x y : I} (ha : Ancestor d K o x y)
      (he : height d K o y = height d K o x + 1) : (projectionGraph d K).Adj x y := by
    have hy : y ≠ o := by intro heq; subst y; rw [height_root] at he; omega
    obtain ⟨a, ha', he', hb, hadj⟩ := parent_exists h hK hy
    have eq := ancestor_height_injective h hK ha ha' (by omega)
    exact eq ▸ hadj
  rcases hxy.2 with hh | hh
  · exact aux hh.1 hh.2
  · exact (aux hh.1 hh.2).symm

private lemma ancestor_distance
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) {o a x : I}
    (ha : Ancestor d K o a x) :
    (RootTree d K o).dist a x ≤ height d K o x - height d K o a := by
  generalize he : height d K o x = n
  induction n using Nat.strong_induction_on generalizing x a with
  | ind n ih =>
    by_cases hax : a = x
    · subst a; simp
    have hx : x ≠ o := by
      intro hx
      subst x
      rcases ha with ha | ha | ha
      · exact hax ha
      · exact hax ha
      · exact Set.notMem_empty a ((large_self h (threshold hK) o) ▸ ha)
    obtain ⟨b, hb, hbheight, hanc, hbg⟩ := parent_exists h hK hx
    have hab := hanc a ha hax
    have hblt : height d K o b < n := by omega
    have hi := ih _ hblt hab rfl
    have hbx : b ≠ x := by intro heq; subst b; omega
    have hedge : (RootTree d K o).Adj b x := ⟨hbx, Or.inl ⟨hb, hbheight⟩⟩
    have ht := (root_tree_connected h hK o).dist_triangle (u := a) (v := b) (w := x)
    have hd := SimpleGraph.dist_eq_one_iff_adj.mpr hedge
    have hle := ancestor_height h hK hab
    omega

set_option linter.style.haveILetI false in
private lemma common_ancestor
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) (o x y : I) :
    ∃ a, Ancestor d K o a x ∧ Ancestor d K o a y ∧
      (largeProjections d K o x ∩ largeProjections d K o y).ncard ≤ height d K o a := by
  classical
  let s := largeProjections d K o x ∩ largeProjections d K o y
  have hs : s.Finite := (large_finite h (threshold hK) o x).inter_of_left _
  by_cases he : s = ∅
  · refine ⟨o, Or.inl rfl, Or.inl rfl, ?_⟩
    change s.ncard ≤ height d K o o
    rw [he, Set.ncard_empty]
    exact Nat.zero_le _
  letI := largeOrder h hK o x
  letI := (large_finite h (threshold hK) o x).fintype
  let s' : Set (largeProjections d K o x) := {a | a.val ∈ largeProjections d K o y}
  have hs' : s'.Finite := Set.toFinite s'
  have hn' : s'.Nonempty := by
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr he
    exact ⟨⟨a, ha.1⟩, ha.2⟩
  obtain ⟨a, ha, hm⟩ := Set.exists_max_image s' id hs' hn'
  refine ⟨a, Or.inr (Or.inr a.property), Or.inr (Or.inr ha), ?_⟩
  have hsub : s ⊆ insert a.val (largeProjections d K o a) := by
    intro b hb
    have hb' : (⟨b, hb.1⟩ : largeProjections d K o x) ∈ s' := hb.2
    have hh := hm ⟨b, hb.1⟩ hb'
    rcases lt_or_eq_of_le hh with hh | hh
    · exact Or.inr (before_middle h hK a.property hb.1 hh)
    · exact Or.inl (congrArg Subtype.val hh)
  have hc := Set.ncard_le_ncard hsub ((large_finite h (threshold hK) o a.val).insert a.val)
  rw [Set.ncard_insert_of_notMem (fun hh : a.val ∈ largeProjections d K o a => hh.2.1 rfl)
    (large_finite h (threshold hK) o a)] at hc
  rwa [height_nonroot a.property.1]

private lemma root_tree_distance
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) (o x y : I) :
    (RootTree d K o).dist x y ≤
      (largeProjections d K o x \ largeProjections d K o y).ncard +
      (largeProjections d K o y \ largeProjections d K o x).ncard + 2 := by
  obtain ⟨a, hax, hay, ha⟩ := common_ancestor h hK o x y
  have h1 := ancestor_distance h hK hax
  have h2 := ancestor_distance h hK hay
  have ht := (root_tree_connected h hK o).dist_triangle (u := x) (v := a) (w := y)
  rw [SimpleGraph.dist_comm (u := x) (v := a)] at ht
  have hx : height d K o x ≤ (largeProjections d K o x).ncard + 1 := by
    by_cases he : x = o
    · subst x; simp [height_root]
    · rw [height_nonroot he]
  have hy : height d K o y ≤ (largeProjections d K o y).ncard + 1 := by
    by_cases he : y = o
    · subst y; simp [height_root]
    · rw [height_nonroot he]
  have hlx := ancestor_height h hK hax
  have hly := ancestor_height h hK hay
  have hc1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (largeProjections d K o x)
    (largeProjections d K o y) (large_finite h (threshold hK) o x)
  have hc2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (largeProjections d K o y)
    (largeProjections d K o x) (large_finite h (threshold hK) o y)
  rw [Set.inter_comm (largeProjections d K o y)] at hc2
  omega

private lemma root_tree_lipschitz
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) (o x y : I) :
    (RootTree d K o).dist x y ≤ 6 * (projectionGraph d K).dist x y := by
  obtain ⟨p, hp⟩ := (connected h hK x y).exists_walk_length_eq_dist
  suffices ∀ {x y}, (p : (projectionGraph d K).Walk x y) →
      (RootTree d K o).dist x y ≤ 6 * p.length by exact hp ▸ this p
  intro x y p
  induction p with
  | nil => simp
  | @cons x v y hx p ih =>
    have he := root_tree_distance h hK o x v
    have h1 := edge_difference h hK hx o
    have h2 := edge_difference h hK hx.symm o
    have ht := (root_tree_connected h hK o).dist_triangle (u := x) (v := v) (w := y)
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma walk_row
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 3 * t ≤ K) {x x' z : I}
    (p : (projectionGraph d K).Walk x x')
    (hfar : ∀ v ∈ p.support, 3 ≤ (projectionGraph d K).dist v z) {w : I} (hw : w ≠ z) :
    d z x w = d z x' w := by
  obtain ⟨a, ha⟩ := last_far h hK (x := x) (z := z)
    (by have hh := hfar x p.start_mem_support; omega)
  obtain ⟨b, hb⟩ := last_far h hK (x := x') (z := z)
    (by have hh := hfar x' p.end_mem_support; omega)
  have he := last_walk h hK p hfar ha hb
  subst b
  have hxz : x ≠ z := by intro he; subst z; have hh := hfar x p.start_mem_support; simp at hh
  have hx'z : x' ≠ z := by intro he; subst z; have hh := hfar x' p.end_mem_support; simp at hh
  rw [h.strong a x z ha.1.1.symm ha.1.2.1.symm hxz
    ((threshold (scale_mono (by omega : 2 ≤ 3))).trans_lt ha.1.2.2) w hw,
    h.strong a x' z hb.1.1.symm hb.1.2.1.symm hx'z
    ((threshold (scale_mono (by omega : 2 ≤ 3))).trans_lt hb.1.2.2) w hw]

private lemma row_of_far
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 3 * t ≤ K) {x x' a w : I} {D : ℕ}
    (hsmall : (projectionGraph d K).dist x x' ≤ D)
    (hfar : D + 3 ≤ (projectionGraph d K).dist x a) (hw : w ≠ a) :
    d a x w = d a x' w := by
  classical
  have hK2 := (scale_mono (t := t) (by omega : 2 ≤ 3)).trans hK
  obtain ⟨p, hp⟩ := (connected h hK2 x x').exists_walk_length_eq_dist
  apply walk_row h hK p _ hw
  intro v hv
  have hd : (projectionGraph d K).dist x v ≤ D :=
    (SimpleGraph.dist_le (p.takeUntil v hv)).trans
      ((p.length_takeUntil_le_length hv).trans (hp ▸ hsmall))
  have ht := (connected h hK2 x v).dist_triangle_left a
  omega

private lemma stable_central
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 3 * t ≤ K)
    {x z x' z' a : I} {D : ℕ} (ha : a ∈ largeProjections d K x z)
    (hx : (projectionGraph d K).dist x x' ≤ D) (hz : (projectionGraph d K).dist z z' ≤ D)
    (hax : D + 3 ≤ (projectionGraph d K).dist x a)
    (haz : D + 3 ≤ (projectionGraph d K).dist z a) : a ∈ largeProjections d K x' z' := by
  have hK2 := (scale_mono (t := t) (by omega : 2 ≤ 3)).trans hK
  have hxa : x' ≠ a := by
    intro he
    subst x'
    omega
  have hza : z' ≠ a := by
    intro he
    subst z'
    omega
  have eq1 := row_of_far h hK hx hax ha.2.1.symm
  have eq2 := row_of_far h hK hz haz hxa
  rw [h.symmetry a z x' ha.2.1.symm hxa, h.symmetry a z' x' hza hxa] at eq2
  exact ⟨hxa.symm, hza.symm, by rw [← eq2, ← eq1]; exact ha.2.2⟩

private lemma rank_injective
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) (x z : I) :
    Set.InjOn (fun a => (largeProjections d K x a).ncard) (largeProjections d K x z) := by
  intro a ha b hb he
  dsimp only at he
  rcases before_total h hK ha hb with hab | hab | hba
  · have hh := prefix_card_lt h hK ha hb hab
    omega
  · exact hab
  · have hh := prefix_card_lt h hK hb ha hba
    omega

set_option linter.style.haveILetI false in
private lemma few_small_rank
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K) (x z : I) (m : ℕ) :
    {a | a ∈ largeProjections d K x z ∧ (largeProjections d K x a).ncard < m}.ncard ≤ m := by
  classical
  let s := {a | a ∈ largeProjections d K x z ∧ (largeProjections d K x a).ncard < m}
  have hs : s.Finite := (large_finite h (threshold hK) x z).subset (fun _ ha => ha.1)
  letI := hs.fintype
  let f : s → Fin m := fun a => ⟨(largeProjections d K x a).ncard, a.property.2⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    exact rank_injective h hK x z a.property.1 b.property.1 (congrArg Fin.val he)
  have hh := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hh
  exact hh

private lemma central_many
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 3 * t ≤ K) (x z : I) (D N : ℕ)
    (hfar : N + 4 * D + 15 ≤ (projectionGraph d K).dist x z) :
    N ≤ {a | a ∈ largeProjections d K x z ∧
      D + 3 ≤ (projectionGraph d K).dist x a ∧ D + 3 ≤ (projectionGraph d K).dist z a}.ncard := by
  classical
  have hK2 := (scale_mono (t := t) (by omega : 2 ≤ 3)).trans hK
  let s := largeProjections d K x z
  let l := {a | a ∈ s ∧ (largeProjections d K x a).ncard < 2 * D + 7}
  let r := {a | a ∈ s ∧ (largeProjections d K z a).ncard < 2 * D + 7}
  let c := {a | a ∈ largeProjections d K x z ∧
      D + 3 ≤ (projectionGraph d K).dist x a ∧ D + 3 ≤ (projectionGraph d K).dist z a}
  have hs := large_finite h (threshold hK2) x z
  have hl : l.Finite := hs.subset (fun _ ha => ha.1)
  have hr : r.Finite := hs.subset (fun _ ha => ha.1)
  have hc : c.Finite := hs.subset (fun _ ha => ha.1)
  have hlc := few_small_rank h hK2 x z (2 * D + 7)
  have hrc : r.ncard ≤ 2 * D + 7 := by
    simpa only [r, s, large_reverse h z x] using few_small_rank h hK2 z x (2 * D + 7)
  have hsub : s \ (l ∪ r) ⊆ c := by
    intro a ha
    have hnl : ¬ (largeProjections d K x a).ncard < 2 * D + 7 := fun hh => ha.2 (Or.inl ⟨ha.1, hh⟩)
    have hnr : ¬ (largeProjections d K z a).ncard < 2 * D + 7 := fun hh => ha.2 (Or.inr ⟨ha.1, hh⟩)
    have hx := card_distance h hK2 x a
    have hz := card_distance h hK2 z a
    exact ⟨ha.1, by omega, by omega⟩
  have hh1 := Set.ncard_le_ncard hsub hc
  have hh2 := Set.ncard_le_ncard_sdiff_add_ncard s (l ∪ r) (hl.union hr)
  have hh3 := Set.ncard_union_le l r
  have hu := distance_upper h hK2 x z
  change l.ncard ≤ 2 * D + 7 at hlc
  change (projectionGraph d K).dist x z ≤ s.ncard + 1 at hu
  change N ≤ c.ncard
  omega

private lemma large_equiv
    {I : Type*} {d : I → I → I → ℝ≥0∞} {K : ℝ≥0∞}
    (e : I ≃ I)
    (he : ∀ y x z, x ≠ y → z ≠ y → d (e y) (e x) (e z) = d y x z)
    (x z : I) : e '' largeProjections d K x z = largeProjections d K (e x) (e z) := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨fun hh => hb.1 (e.injective hh), fun hh => hb.2.1 (e.injective hh), by
      rw [he b x z hb.1.symm hb.2.1.symm]; exact hb.2.2⟩
  · intro ha
    obtain ⟨b, rfl⟩ := e.surjective a
    have hbx : b ≠ x := fun hh => ha.1 (congrArg e hh)
    have hbz : b ≠ z := fun hh => ha.2.1 (congrArg e hh)
    exact ⟨b, ⟨hbx, hbz, by rw [← he b x z hbx.symm hbz.symm]; exact ha.2.2⟩, rfl⟩

private def graphIso
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (e : I ≃ I)
    (he : ∀ y x z, x ≠ y → z ≠ y → d (e y) (e x) (e z) = d y x z) :
    projectionGraph d K ≃g projectionGraph d K where
  toEquiv := e
  map_rel_iff' := by
    intro x z
    rw [edge_iff h, edge_iff h, ← large_equiv e he]
    simp only [e.injective.ne_iff, Set.image_eq_empty]

private lemma action_distance
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞} {G : Type*} [Group G] [MulAction G I]
    (h : StrongProjectionAxioms d t)
    (hg : ∀ g : G, ∀ y x z, x ≠ y → z ≠ y → d (g • y) (g • x) (g • z) = d y x z)
    (g : G) (x z : I) : (projectionGraph d K).dist (g • x) (g • z) = (projectionGraph d K).dist x z :=
  (graphIso h (MulAction.toPerm g) (hg g)).dist_eq x z

private lemma rank_action
    {I : Type*} {d : I → I → I → ℝ≥0∞} {K : ℝ≥0∞} {G : Type*} [Group G] [MulAction G I]
    (hg : ∀ g : G, ∀ y x z, x ≠ y → z ≠ y → d (g • y) (g • x) (g • z) = d y x z)
    (g : G) (x a : I) : (largeProjections d K (g • x) (g • a)).ncard = (largeProjections d K x a).ncard := by
  have he := large_equiv (K := K) (MulAction.toPerm g) (hg g) x a
  simp only [MulAction.toPerm_apply] at he
  rw [← he, Set.ncard_image_of_injective _ (MulAction.injective g)]

private lemma rank_shift
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞} {G : Type*} [Group G] [MulAction G I]
    (h : StrongProjectionAxioms d t) (hK : 2 * t ≤ K)
    (hg : ∀ g : G, ∀ y x z, x ≠ y → z ≠ y → d (g • y) (g • x) (g • z) = d y x z)
    {g : G} {x a : I} {D : ℕ} (hx : (projectionGraph d K).dist x (g • x) ≤ D) :
    (largeProjections d K x (g • a)).ncard ≤ (largeProjections d K x a).ncard + 2 * D ∧
      (largeProjections d K x a).ncard ≤ (largeProjections d K x (g • a)).ncard + 2 * D := by
  have hf := large_finite h (threshold hK)
  have h1 := distance_difference h hK x (g • x) (g • a)
  have h2 := distance_difference h hK (g • x) x (g • a)
  have hc1 := Set.ncard_le_ncard_sdiff_add_ncard (largeProjections d K (g • a) x)
    (largeProjections d K (g • a) (g • x)) (hf _ _)
  have hc2 := Set.ncard_le_ncard_sdiff_add_ncard (largeProjections d K (g • a) (g • x))
    (largeProjections d K (g • a) x) (hf _ _)
  rw [large_reverse h (g • a) (g • x), rank_action hg] at hc1 hc2
  rw [large_reverse h (g • a) x] at hc1 hc2 h1 h2
  rw [large_reverse h (g • a) (g • x)] at h1 h2
  rw [SimpleGraph.dist_comm (u := g • x) (v := x)] at h2
  constructor <;> omega

private lemma central_image
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞} {G : Type*} [Group G] [MulAction G I]
    (h : StrongProjectionAxioms d t) (hK : 3 * t ≤ K)
    (hg : ∀ g : G, ∀ y x z, x ≠ y → z ≠ y → d (g • y) (g • x) (g • z) = d y x z)
    {g : G} {x z a : I} {D : ℕ}
    (ha : a ∈ largeProjections d K x z)
    (hx : (projectionGraph d K).dist x (g • x) ≤ D)
    (hz : (projectionGraph d K).dist z (g • z) ≤ D)
    (hax : D + 3 ≤ (projectionGraph d K).dist x a)
    (haz : D + 3 ≤ (projectionGraph d K).dist z a) :
    g • a ∈ largeProjections d K x z := by
  have hx' : (projectionGraph d K).dist x (g⁻¹ • x) ≤ D := by
    have he := action_distance (K := K) h hg g (g⁻¹ • x) x
    simp only [smul_inv_smul] at he
    rw [SimpleGraph.dist_comm (u := x) (v := g⁻¹ • x), ← he]
    exact hx
  have hz' : (projectionGraph d K).dist z (g⁻¹ • z) ≤ D := by
    have he := action_distance (K := K) h hg g (g⁻¹ • z) z
    simp only [smul_inv_smul] at he
    rw [SimpleGraph.dist_comm (u := z) (v := g⁻¹ • z), ← he]
    exact hz
  have ha' := stable_central h hK ha hx' hz' hax haz
  have hh : g • a ∈ (MulAction.toPerm g) '' largeProjections d K (g⁻¹ • x) (g⁻¹ • z) := ⟨a, ha', rfl⟩
  rw [large_equiv (MulAction.toPerm g) (hg g)] at hh
  simpa only [MulAction.toPerm_apply, smul_inv_smul] using hh

private lemma finite_fibers_bound {A B : Type*} [Fintype B] (s : Set A) (f : A → B) (n : ℕ)
    (hf : ∀ b, {a | a ∈ s ∧ f a = b}.encard ≤ n) :
    s.encard ≤ (Fintype.card B * n : ℕ) := by
  have he : s = ⋃ b : B, {a | a ∈ s ∧ f a = b} := by
    ext a
    simp
  rw [he]
  apply (Set.encard_iUnion_le_of_fintype _).trans
  calc
    ∑ b : B, {a | a ∈ s ∧ f a = b}.encard ≤ ∑ _b : B, (n : ℕ∞) := Finset.sum_le_sum (fun b _ => hf b)
    _ = (Fintype.card B * n : ℕ) := by simp [nsmul_eq_mul]

private lemma acylindrical_nat
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞} {G : Type*} [Group G] [MulAction G I]
    (h : StrongProjectionAxioms d t) (hK : 3 * t ≤ K)
    (hg : ∀ g : G, ∀ y x z, x ≠ y → z ≠ y → d (g • y) (g • x) (g • z) = d y x z)
    (N B : ℕ)
    (hstab : ∀ x z (s : Finset I), (↑s : Set I) ⊆ largeProjections d K x z → s.card = N →
      {g : G | ∀ a ∈ s, g • a = a}.encard ≤ B)
    (D : ℕ) : ∃ L C : ℕ, 0 < L ∧ 0 < C ∧ ∀ x z,
      L ≤ (projectionGraph d K).dist x z →
      {g : G | (projectionGraph d K).dist x (g • x) ≤ D ∧
        (projectionGraph d K).dist z (g • z) ≤ D}.encard ≤ C := by
  classical
  refine ⟨N + 4 * D + 15, (4 * D + 1) ^ N * B + 1, by omega, by omega, ?_⟩
  intro x z hxz
  have hK2 := (scale_mono (t := t) (by omega : 2 ≤ 3)).trans hK
  let c := {a | a ∈ largeProjections d K x z ∧
      D + 3 ≤ (projectionGraph d K).dist x a ∧ D + 3 ≤ (projectionGraph d K).dist z a}
  have hc : c.Finite := (large_finite h (threshold hK2) x z).subset (fun _ ha => ha.1)
  obtain ⟨s, hs, hcard⟩ := Set.exists_subset_card_eq (central_many h hK x z D N hxz)
  have hsfin : s.Finite := hc.subset hs
  let F := hsfin.toFinset
  have hFc : (↑F : Set I) ⊆ c := by simpa only [F, Set.Finite.coe_toFinset] using hs
  have hFN : F.card = N := by simpa only [F, ← Set.ncard_eq_toFinset_card] using hcard
  have hF : (↑F : Set I) ⊆ largeProjections d K x z := fun a ha => (hFc ha).1
  let S : Set G := {g | (projectionGraph d K).dist x (g • x) ≤ D ∧
        (projectionGraph d K).dist z (g • z) ≤ D}
  let rank : I → ℕ := fun a => (largeProjections d K x a).ncard
  let code : G → (F → Fin (4 * D + 1)) := fun g a =>
    if hgS : g ∈ S then
      ⟨rank (g • a.val) + 2 * D - rank a.val, by
        have hh := rank_shift h hK2 hg (a := a.val) hgS.1
        dsimp only [rank]
        omega⟩
    else ⟨0, by omega⟩
  have code_eq {g g' : G} (hgS : g ∈ S) (hg'S : g' ∈ S) (he : code g = code g') :
      ∀ a ∈ F, g • a = g' • a := by
    intro a ha
    have he' := congrArg Fin.val (congrFun he (⟨a, ha⟩ : F))
    simp only [code, hgS, hg'S, ↓reduceDIte] at he'
    have hg1 := rank_shift h hK2 hg (a := a) hgS.1
    have hg2 := rank_shift h hK2 hg (a := a) hg'S.1
    have hr : rank (g • a) = rank (g' • a) := by dsimp only [rank] at he' ⊢; omega
    have hac := hFc ha
    exact rank_injective h hK2 x z
      (central_image h hK hg hac.1 hgS.1 hgS.2 hac.2.1 hac.2.2)
      (central_image h hK hg hac.1 hg'S.1 hg'S.2 hac.2.1 hac.2.2) hr
  have hbound : ∀ v : F → Fin (4 * D + 1), {g | g ∈ S ∧ code g = v}.encard ≤ B := by
    intro v
    by_cases he : {g | g ∈ S ∧ code g = v}.Nonempty
    · obtain ⟨g0, hg0⟩ := he
      let H : Set G := {g | ∀ a ∈ F, g • a = a}
      have hH : H.encard ≤ B := hstab x z F hF hFN
      have hmap : Set.MapsTo (fun g : G => g0⁻¹ * g) {g | g ∈ S ∧ code g = v} H := by
        intro g hg' a ha
        rw [mul_smul, code_eq hg'.1 hg0.1 (hg'.2.trans hg0.2.symm) a ha, inv_smul_smul]
      have hinj : Set.InjOn (fun g : G => g0⁻¹ * g) {g | g ∈ S ∧ code g = v} :=
        fun a _ b _ hh => mul_left_cancel hh
      exact (Set.encard_le_encard_of_injOn hmap hinj).trans hH
    · rw [Set.not_nonempty_iff_eq_empty.mp he, Set.encard_empty]
      exact zero_le
  have hh := finite_fibers_bound S code B hbound
  have hcc : Fintype.card (F → Fin (4 * D + 1)) = (4 * D + 1) ^ N := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hFN]
  rw [hcc] at hh
  exact hh.trans (by exact_mod_cast Nat.le_succ ((4 * D + 1) ^ N * B))

set_option linter.style.haveILetI false in
private lemma quasi_tree
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞}
    (h : StrongProjectionAxioms d t) (hK : 3 * t ≤ K) :
    IsQuasiTree (projectionGraph d K) := by
  classical
  have hK2 := (scale_mono (t := t) (by omega : 2 ≤ 3)).trans hK
  refine ⟨connected h hK2, ?_⟩
  by_cases hi : Nonempty I
  · let o := Classical.choice hi
    refine ⟨I, RootTree d K o, id, 6, 0, (root_tree_connected h hK2 o).preconnected,
      root_tree_acyclic h hK2 o, by norm_num, le_rfl, ?_, ?_⟩
    · intro x z
      constructor
      · have hh := root_tree_lipschitz h hK2 o x z
        simpa only [id_eq, mul_comm, add_zero, Nat.cast_mul, Nat.cast_ofNat] using
          (show ((RootTree d K o).dist x z : ℝ) ≤ (6 * (projectionGraph d K).dist x z : ℕ) by exact_mod_cast hh)
      · have hh := (root_tree_connected h hK2 o x z).dist_anti (root_tree_subgraph h hK2 o)
        have hh' : ((projectionGraph d K).dist x z : ℝ) ≤ (RootTree d K o).dist x z := by exact_mod_cast hh
        have hp : (0 : ℝ) ≤ (RootTree d K o).dist x z := Nat.cast_nonneg _
        dsimp only [id_eq]
        linarith
    · intro a
      exact ⟨a, by simp⟩
  · letI : IsEmpty I := not_nonempty_iff.mp hi
    refine ⟨I, ⊥, id, 1, 0, ?_, ?_, le_rfl, le_rfl, ?_, ?_⟩
    · intro x; exact isEmptyElim x
    · exact SimpleGraph.isAcyclic_bot
    · intro x; exact isEmptyElim x
    · intro x; exact isEmptyElim x

private lemma acylindrical
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {K : ℝ≥0∞} {G : Type*} [Group G] [MulAction G I]
    (h : StrongProjectionAxioms d t) (hK : 3 * t ≤ K)
    (hg : ∀ g : G, ∀ y x z, x ≠ y → z ≠ y → d (g • y) (g • x) (g • z) = d y x z)
    (N B : ℕ)
    (hstab : ∀ x z (s : Finset I), (↑s : Set I) ⊆ largeProjections d K x z → s.card = N →
      {g : G | ∀ a ∈ s, g • a = a}.encard ≤ B) : IsAcylindrical G (projectionGraph d K) := by
  intro D hD
  obtain ⟨n, hn⟩ := exists_nat_gt D
  obtain ⟨L, C, hL, hC, hh⟩ := acylindrical_nat h hK hg N B hstab n
  refine ⟨L, C, by exact_mod_cast hL, hC, ?_⟩
  intro x z hxz
  apply (Set.encard_mono (b := {g : G | (projectionGraph d K).dist x (g • x) ≤ n ∧
    (projectionGraph d K).dist z (g • z) ≤ n}) ?_).trans (hh x z (by exact_mod_cast hxz))
  intro g hg'
  exact ⟨by exact_mod_cast hg'.1.trans hn.le, by exact_mod_cast hg'.2.trans hn.le⟩

end Reconstruction.StrongGeometry

namespace Reconstruction


private def SmallRow
    {I : Type*}
    (d : I → I → I → ℝ≥0∞) (t : ℝ≥0∞) (y : I) : Prop :=
  ∀ x z, x ≠ y → z ≠ y → d y x z ≤ 2 * t

private noncomputable def finalDistance
    {I : Type*}
    (d : I → I → I → ℝ≥0∞) (t : ℝ≥0∞)
    (y x z : I) : ℝ≥0∞ := by
  classical
  exact if SmallRow d t y then 0 else newDistance d t y x z

private lemma final_bounds
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) {y x z : I} (hxy : x ≠ y) (hzy : z ≠ y) :
    d y x z - 2 * t ≤ finalDistance d t y x z ∧ finalDistance d t y x z ≤ d y x z + 2 * t := by
  classical
  unfold finalDistance
  split_ifs with hs
  · exact ⟨tsub_eq_zero_of_le (hs x z hxy hzy) ▸ le_rfl, zero_le⟩
  · exact ⟨tsub_le_iff_right.mpr (new_bounds h hxy hzy).1, (new_bounds h hxy hzy).2⟩

private lemma final_strong
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) : StrongProjectionAxioms (finalDistance d t) (11 * t) := by
  classical
  have hs := new_strong h
  constructor
  · intro y x z hx hz
    unfold finalDistance
    split_ifs
    · rfl
    · exact hs.symmetry y x z hx hz
  · intro y x z w hx hz hw
    unfold finalDistance
    split_ifs
    · simp
    · exact hs.triangle y x z w hx hz hw
  · intro y x z hx hz hxz hd w hw
    have hlarge : 11 * t < newDistance d t y x z := by
      unfold finalDistance at hd
      split_ifs at hd with hh
      · exact (not_lt_of_ge zero_le hd).elim
      · exact hd
    unfold finalDistance
    split_ifs
    · rfl
    · exact hs.strong y x z hx hz hxz hlarge w hw
  · intro y x hx
    unfold finalDistance
    split_ifs
    · exact zero_le
    · exact hs.diagonal y x hx
  · intro x z
    apply (hs.finite x z).subset
    rintro y ⟨hyx, hyz, hd⟩
    refine ⟨hyx, hyz, ?_⟩
    unfold finalDistance at hd
    split_ifs at hd with hh
    · exact (not_lt_of_ge zero_le hd).elim
    · exact hd


private lemma nonsmall_nonempty
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {Y : I → Type*} [∀ y, MetricSpace (Y y)]
    (h : ProjectionAxioms d t) (π : ∀ y, I → Set (Y y))
    (hπ : ∀ y x z, x ≠ y → z ≠ y → d y x z = Metric.ediam (π y x ∪ π y z))
    {y : I} (hs : ¬ SmallRow d t y) {x : I} (hx : x ≠ y) : (π y x).Nonempty := by
  by_contra hn
  have he := Set.not_nonempty_iff_eq_empty.mp hn
  apply hs
  intro a b ha hb
  have haa : d y a a ≤ t := h.diagonal y a ha
  have hbb : d y b b ≤ t := h.diagonal y b hb
  have hax : d y a x ≤ t := by
    rw [hπ y a x ha hx, he, Set.union_empty]
    simpa only [hπ y a a ha ha, Set.union_self] using haa
  have hxb : d y x b ≤ t := by
    rw [hπ y x b hx hb, he, Set.empty_union]
    simpa only [hπ y b b hb hb, Set.union_self] using hbb
  exact (h.triangle y a x b ha hx hb).trans (by simpa [two_mul] using add_le_add hax hxb)

private noncomputable def finalProjection
    {I : Type*} {Y : I → Type*}
    (π : ∀ y, I → Set (Y y)) (d : I → I → I → ℝ≥0∞)
    (t : ℝ≥0∞) (y x : I) : Set (Y y) := by
  classical
  exact if SmallRow d t y then ∅ else newProjection π d t y x

private lemma final_projection_diameter
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {Y : I → Type*} [∀ y, MetricSpace (Y y)]
    (h : ProjectionAxioms d t) (π : ∀ y, I → Set (Y y))
    (hπ : ∀ y x z, x ≠ y → z ≠ y → d y x z = Metric.ediam (π y x ∪ π y z))
    {y x z : I} (hx : x ≠ y) (hz : z ≠ y) :
    finalDistance d t y x z = Metric.ediam (finalProjection π d t y x ∪ finalProjection π d t y z) := by
  classical
  unfold finalDistance finalProjection
  split_ifs
  · simp
  · exact new_projection_diameter h π hπ hx hz

private lemma final_projection_near
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {Y : I → Type*} [∀ y, MetricSpace (Y y)]
    (h : ProjectionAxioms d t) (π : ∀ y, I → Set (Y y))
    (hπ : ∀ y x z, x ≠ y → z ≠ y → d y x z = Metric.ediam (π y x ∪ π y z))
    {y x : I} (hx : x ≠ y) :
    finalProjection π d t y x ⊆ {u | Metric.infEDist u (π y x) ≤ t} := by
  classical
  unfold finalProjection
  split_ifs with hs
  · exact Set.empty_subset _
  · exact new_projection_near h π hπ hx (nonsmall_nonempty h π hπ hs hx)

private lemma small_equiv
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (e : I ≃ I)
    (he : ∀ y x z, x ≠ y → z ≠ y → d (e y) (e x) (e z) = d y x z) (y : I) :
    SmallRow d t (e y) ↔ SmallRow d t y := by
  constructor
  · intro hs x z hx hz
    rw [← he y x z hx hz]
    exact hs (e x) (e z) (fun hh => hx (e.injective hh)) (fun hh => hz (e.injective hh))
  · intro hs x z hx hz
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective z
    have ha : a ≠ y := fun hh => hx (congrArg e hh)
    have hb : b ≠ y := fun hh => hz (congrArg e hh)
    rw [he y a b ha hb]
    exact hs a b ha hb

private lemma new_distance_equiv
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) (e : I ≃ I)
    (he : ∀ y x z, x ≠ y → z ≠ y → d (e y) (e x) (e z) = d y x z) (y x z : I) :
    newDistance d t (e y) (e x) (e z) = newDistance d t y x z := by
  have hU : Penultimate d t (e y) (e x) ∪ Penultimate d t (e y) (e z) =
      e '' (Penultimate d t y x ∪ Penultimate d t y z) := by
    rw [Set.image_union, penultimate_equiv h e he x y, penultimate_equiv h e he z y]
  have avoid : ∀ {a : I}, a ∈ Penultimate d t y x ∪ Penultimate d t y z → a ≠ y := by
    rintro a (ha | ha) <;> exact penultimate_avoids ha
  unfold newDistance
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun b => ?_
    obtain ⟨a', ha', hae⟩ : a.val ∈ e '' (Penultimate d t y x ∪ Penultimate d t y z) :=
      hU ▸ a.property
    obtain ⟨b', hb', hbe⟩ : b.val ∈ e '' (Penultimate d t y x ∪ Penultimate d t y z) :=
      hU ▸ b.property
    rw [← hae, ← hbe, he y a' b' (avoid ha') (avoid hb')]
    exact le_iSup_of_le ⟨a', ha'⟩ (le_iSup_of_le ⟨b', hb'⟩ le_rfl)
  · refine iSup_le fun a => iSup_le fun b => ?_
    have ha : e a.val ∈ Penultimate d t (e y) (e x) ∪ Penultimate d t (e y) (e z) :=
      hU ▸ ⟨a.val, a.property, rfl⟩
    have hb : e b.val ∈ Penultimate d t (e y) (e x) ∪ Penultimate d t (e y) (e z) :=
      hU ▸ ⟨b.val, b.property, rfl⟩
    rw [← he y a.val b.val (avoid a.property) (avoid b.property)]
    exact le_iSup_of_le ⟨e a.val, ha⟩ (le_iSup_of_le ⟨e b.val, hb⟩ le_rfl)

/-- The reconstructed distances are invariant under every permutation preserving the
original distances. -/
private lemma final_distance_equiv
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ProjectionAxioms d t) (e : I ≃ I)
    (he : ∀ y x z, x ≠ y → z ≠ y → d (e y) (e x) (e z) = d y x z) (y x z : I) :
    finalDistance d t (e y) (e x) (e z) = finalDistance d t y x z := by
  classical
  unfold finalDistance
  by_cases hs : SmallRow d t y
  · rw [ite_eq_left ((small_equiv e he y).mpr hs), ite_eq_left hs]
  · rw [ite_eq_right (fun h' => hs ((small_equiv e he y).mp h')), ite_eq_right hs]
    exact new_distance_equiv h e he y x z

private lemma final_projection_equiv
    {I : Type*} {d : I → I → I → ℝ≥0∞} {t : ℝ≥0∞} {Y : I → Type*} [∀ y, MetricSpace (Y y)]
    (h : ProjectionAxioms d t) (π : ∀ y, I → Set (Y y))
    (hπ : ∀ y x z, x ≠ y → z ≠ y → d y x z = Metric.ediam (π y x ∪ π y z))
    (e : I ≃ I) (F : ∀ y, Y y ≃ᵢ Y (e y))
    (he : ∀ y x, x ≠ y → F y '' π y x = π (e y) (e x))
    {y x : I} (hx : x ≠ y) :
    F y '' finalProjection π d t y x = finalProjection π d t (e y) (e x) := by
  classical
  have hd : ∀ y x z, x ≠ y → z ≠ y → d (e y) (e x) (e z) = d y x z := by
    intro y x z hx hz
    rw [hπ (e y) (e x) (e z) (fun hh => hx (e.injective hh)) (fun hh => hz (e.injective hh)),
      ← he y x hx, ← he y z hz, ← Set.image_union, (F y).ediam_image, hπ y x z hx hz]
  unfold finalProjection
  rw [small_equiv e hd]
  split_ifs
  · simp
  · exact new_projection_equiv h π hπ e F he hx

end Reconstruction

/-- Given coarse projection distances with constant `θ`, there exist strong projection
distances with constant `11 * θ` differing by at most `2 * θ` away from the projecting index.
Every index permutation preserving the original distances off the projecting index preserves the
new distances. Their projection graph at threshold `K ≥ 33 * θ` is a quasi-tree.

If the original distances are diameters of unions of projection sets in metric fibers, the new
distances have such a realization by projection sets in the closed `θ`-neighborhoods of the
original ones. An action by fiber isometries preserving the original projections preserves the new
projections and acts isometrically on the projection graph at each such threshold. The graph
action is acylindrical when pointwise stabilizers of `N`-element subsets of its large projection
sets have uniformly bounded cardinality for some `N`.

This is Bestvina, Bromberg, Fujiwara and Sisto's Theorem 4.1 with the projection-graph
consequences of Theorems 3.5 and 3.9. -/
public theorem exists_strongProjectionDistances_of_projectionAxioms
    {I : Type u} (Y : I → Type v) [∀ y, MetricSpace (Y y)]
    (θ : ℝ≥0) (dπ : I → I → I → ℝ≥0∞)
    (hπ : ProjectionAxioms dπ (θ : ℝ≥0∞)) :
    ∃ d : I → I → I → ℝ≥0∞,
      StrongProjectionAxioms d (11 * (θ : ℝ≥0∞)) ∧
      (∀ y x z, x ≠ y → z ≠ y →
        dπ y x z - 2 * (θ : ℝ≥0∞) ≤ d y x z ∧
        d y x z ≤ dπ y x z + 2 * (θ : ℝ≥0∞)) ∧
      (∀ e : I ≃ I, (∀ y x z, x ≠ y → z ≠ y → dπ (e y) (e x) (e z) = dπ y x z) →
        ∀ y x z, d (e y) (e x) (e z) = d y x z) ∧
      (∀ K : ℝ≥0, 33 * θ ≤ K → IsQuasiTree (projectionGraph d (K : ℝ≥0∞))) ∧
      ∀ π : ∀ y, I → Set (Y y),
        (∀ y x z, x ≠ y → z ≠ y →
          dπ y x z = Metric.ediam (π y x ∪ π y z)) →
        ∃ π' : ∀ y, I → Set (Y y),
          (∀ y x, x ≠ y →
            π' y x ⊆ {a | Metric.infEDist a (π y x) ≤ (θ : ℝ≥0∞)}) ∧
          (∀ y x z, x ≠ y → z ≠ y →
            d y x z = Metric.ediam (π' y x ∪ π' y z)) ∧
          ∀ (G : Type w) [Group G] [MulAction G I]
            (A : IsometricFamilyAction Y G),
            (∀ g y x, x ≠ y → A.fiber g y '' π y x = π (g • y) (g • x)) →
            (∀ g y x, x ≠ y → A.fiber g y '' π' y x = π' (g • y) (g • x)) ∧
            ∀ K : ℝ≥0, 33 * θ ≤ K →
              (∀ g : G, ∀ x z,
                (projectionGraph d (K : ℝ≥0∞)).dist (g • x) (g • z) =
                  (projectionGraph d (K : ℝ≥0∞)).dist x z) ∧
              ∀ N B : ℕ,
                (∀ x z (s : Finset I), (↑s : Set I) ⊆ largeProjections d (K : ℝ≥0∞) x z →
                  s.card = N → {g : G | ∀ a ∈ s, g • a = a}.encard ≤ B) →
                IsAcylindrical G (projectionGraph d (K : ℝ≥0∞)) := by
  classical
  let d := Reconstruction.finalDistance dπ (θ : ℝ≥0∞)
  have hd : StrongProjectionAxioms d (11 * (θ : ℝ≥0∞)) := Reconstruction.final_strong hπ
  have hK' : ∀ K : ℝ≥0, 33 * θ ≤ K → 3 * (11 * (θ : ℝ≥0∞)) ≤ (K : ℝ≥0∞) := by
    intro K hK
    have hh : (33 : ℝ≥0∞) * (θ : ℝ≥0∞) ≤ (K : ℝ≥0∞) := by exact_mod_cast hK
    simpa only [← mul_assoc, show (3 : ℝ≥0∞) * 11 = 33 by norm_num] using hh
  refine ⟨d, hd, fun y x z hx hz => Reconstruction.final_bounds hπ hx hz,
    fun e he y x z => Reconstruction.final_distance_equiv hπ e he y x z,
    fun K hK => Reconstruction.StrongGeometry.quasi_tree hd (hK' K hK), ?_⟩
  intro π hdiam
  let π' := Reconstruction.finalProjection π dπ (θ : ℝ≥0∞)
  have hdiam' : ∀ y x z, x ≠ y → z ≠ y → d y x z = Metric.ediam (π' y x ∪ π' y z) :=
    fun y x z hx hz => Reconstruction.final_projection_diameter hπ π hdiam hx hz
  refine ⟨π', fun y x hx => Reconstruction.final_projection_near hπ π hdiam hx, hdiam', ?_⟩
  intro G instG instGI A hA
  have hA' : ∀ g y x, x ≠ y → A.fiber g y '' π' y x = π' (g • y) (g • x) := by
    intro g y x hx
    exact Reconstruction.final_projection_equiv hπ π hdiam (MulAction.toPerm g)
      (A.fiber g) (hA g) hx
  refine ⟨hA', ?_⟩
  have hg : ∀ g : G, ∀ y x z, x ≠ y → z ≠ y → d (g • y) (g • x) (g • z) = d y x z := by
    intro g y x z hx hz
    rw [hdiam' (g • y) (g • x) (g • z) (fun he => hx (smul_left_cancel g he))
      (fun he => hz (smul_left_cancel g he)), ← hA' g y x hx, ← hA' g y z hz,
      ← Set.image_union, (A.fiber g y).ediam_image, hdiam' y x z hx hz]
  intro K hK
  exact ⟨Reconstruction.StrongGeometry.action_distance hd hg,
    fun N B hstab => Reconstruction.StrongGeometry.acylindrical hd (hK' K hK) hg N B hstab⟩

end ProjectionComplex
