/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nine is the least edge count in unit-distance dimension four

An embedding of a smaller graph can be extended across a vertex of degree at most two if
its two neighbors are first joined by an edge. At most eight edges leave at most five vertices
when every degree is at least three. The obstruction at nine edges is the complete bipartite
graph with three vertices on each side: its two triples span orthogonal direction spaces.

Source: J. Chaffee and M. Noble, *Dimension 4 and dimension 5 graphs with minimum edge set*,
Australasian Journal of Combinatorics 64 (2016), §1, p. 327, and Theorem 6, pp. 328–329,
for the shorter proof of R. F. House’s 2013 result. Their §2, Lemmas 1–4, p. 328, records
the dimension results of Erdős, Harary and Tutte (1965).
The statement being proved is from UnsolvedMath record UM-30007121 (`EP-1007`),
`ulamai/UnsolvedMath` v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.UnitDistanceDimensionFourEdgesErdosProblem1007Wanted

/-- **Unit-distance embedding of a graph.**
An injective placement in $\mathbb R^n$ has unit length on every edge. No distance is
prescribed between nonadjacent vertices.

Source: Chaffee and Noble, [§1, p. 327](https://ajc.maths.uq.edu.au/download/64/ajc_v64_p327.pdf#page=1),
for unit-distance representations, not necessarily induced. -/
def HasUnitEmbedding {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ f : V → EuclideanSpace ℝ (Fin n), Function.Injective f ∧
    ∀ u v, G.Adj u v → dist (f u) (f v) = 1

/-- **Euclidean unit-distance dimension.**
The dimension of a finite graph is the least $n$ for which it has an injective unit-distance
embedding in $\mathbb R^n$.

Source: Chaffee and Noble, [§1, p. 327](https://ajc.maths.uq.edu.au/download/64/ajc_v64_p327.pdf#page=1). -/
noncomputable def graphDimension {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n | HasUnitEmbedding G n}

/-- **Minimum edge count in unit-distance dimension four.**
The assertion is that nine is the least number of edges among finite graphs of dimension four.

Source: T. F. Bloom, [Erdős Problems, Problem 1007](https://www.erdosproblems.com/1007),
question and its reported resolution. -/
def minEdgesDimensionFourEqNine : Prop :=
  IsLeast {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), graphDimension G = 4 ∧
    G.edgeSet.ncard = m} 9

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

open EuclideanGeometry
open scoped InnerProductSpace RealInnerProductSpace Pointwise

private def point {n : ℕ} (x : Fin n → ℝ) : E n := WithLp.toLp 2 x

private theorem sqdist {n : ℕ} (p q : E n) :
    dist p q ^ 2 = ∑ i, (p i - q i) ^ 2 := by
  simp only [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs]

private theorem unit {n : ℕ} {p q : E n} (h : ∑ i, (p i - q i) ^ 2 = 1) : dist p q = 1 := by
  rw [← sqdist] at h; nlinarith [dist_nonneg (x := p) (y := q)]

private def e₁ : E 3 := point ![1, 0, 0]
private noncomputable def circle (t : ℝ) : E 3 := point ![1 / 2, t, Real.sqrt (3 / 4 - t ^ 2)]

private theorem circle_dist {t : ℝ} (ht : t ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    dist (circle t) 0 = 1 ∧ dist (circle t) e₁ = 1 := by
  have bound : 0 ≤ 3 / 4 - t ^ 2 := by
    nlinarith [ht.1, ht.2, mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)]
  have sq := Real.sq_sqrt bound
  constructor <;> apply unit <;> simp [Fin.sum_univ_three, circle, point, e₁] <;> nlinarith

/-- **A fresh unit neighbor of two points at unit distance in three dimensions.**
Given two points $a,b$ at distance one in $\mathbb R^3$ and any finite forbidden set, a point
outside that set can be chosen at distance one from both $a$ and $b$.

Source: Chaffee and Noble, [proof of Theorem 6, p. 329](https://ajc.maths.uq.edu.au/download/64/ajc_v64_p327.pdf#page=3),
where the common unit neighbors form a circle. -/
theorem exists_fresh_unit_neighbor (a b : EuclideanSpace ℝ (Fin 3)) (hab : dist a b = 1)
    (T : Finset (EuclideanSpace ℝ (Fin 3))) : ∃ x ∉ T, dist x a = 1 ∧ dist x b = 1 := by
  classical
  have normE : ‖e₁‖ = 1 := by
    have h : dist e₁ 0 = 1 := unit (by simp [Fin.sum_univ_three, e₁, point])
    simpa using h
  let U := (ℝ ∙ (e₁ - (b - a)))ᗮ.reflection
  have mapE : U e₁ = b - a :=
    Submodule.reflection_sub (by rwa [normE, ← dist_eq_norm, dist_comm, eq_comm])
  let readY := fun x : E 3 ↦ U.symm (x - a) 1
  obtain ⟨t, ht, hout⟩ :=
    (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1 / 2)).exists_notMem_finset (T.image readY)
  let x := U (circle t) + a
  have ycoord : readY x = t := by simp [readY, x, circle, point]
  refine ⟨x, fun hx ↦ hout (ycoord ▸ Finset.mem_image_of_mem readY hx), ?_, ?_⟩
  · simpa [x] using (show dist (U (circle t) + a) (U 0 + a) = 1 by simpa using (circle_dist ht).1)
  · have ub : U e₁ + a = b := by rw [mapE]; abel
    rw [← ub]; simpa [x] using (circle_dist ht).2

-- Each triple is cospherical and hence affinely independent. The cross-distances give
-- orthogonality of the full spans of differences, not just of two selected edges.
private theorem geom_bound {n : ℕ} (a b : Fin 3 → E n) (ha : Function.Injective a)
    (hb : Function.Injective b) (h : ∀ i j, dist (a i) (b j) = 1) : 4 ≤ n := by
  have ca : Cospherical (Set.range a) := ⟨b 0, 1, by rintro _ ⟨i, rfl⟩; exact h i 0⟩
  have cb : Cospherical (Set.range b) := ⟨a 0, 1, by rintro _ ⟨i, rfl⟩; rw [dist_comm]; exact h 0 i⟩
  let A := vectorSpan ℝ (Set.range a)
  let B := vectorSpan ℝ (Set.range b)
  have dimA : Module.finrank ℝ A = 2 :=
    (ca.affineIndependent Set.Subset.rfl ha).finrank_vectorSpan rfl
  have dimB : Module.finrank ℝ B = 2 :=
    (cb.affineIndependent Set.Subset.rfl hb).finrank_vectorSpan rfl
  have ortho : A ⟂ B := by
    rw [show A = Submodule.span ℝ (Set.range a -ᵥ Set.range a) from rfl,
      show B = Submodule.span ℝ (Set.range b -ᵥ Set.range b) from rfl, Submodule.isOrtho_span]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ _ ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
    apply inner_vsub_vsub_of_dist_eq_of_dist_eq <;> simp only [dist_comm (b _) (a _), h]
  have le := Submodule.finrank_mono ortho.ge
  have sum := A.finrank_add_finrank_orthogonal
  rw [dimA, finrank_euclideanSpace_fin] at sum; rw [dimB] at le; omega

open SimpleGraph

-- Four corners of a regular tetrahedron and the reflection of its fourth corner through
-- the opposite face. Integer coordinates are scaled by the common edge length √72.
private def template : Fin 5 → Fin 3 → ℤ :=
  ![![3, 3, 3], ![3, -3, -3], ![-3, 3, -3], ![-3, -3, 3], ![5, 5, -5]]

private noncomputable def position (i : Fin 5) : E 3 :=
  point fun k ↦ (template i k : ℝ) / Real.sqrt 72

private theorem position_inj : Function.Injective position := by
  intro i j eq
  apply (by decide : Function.Injective template)
  funext k
  have h := congrArg (fun p : E 3 ↦ p k) eq
  change (template i k : ℝ) / Real.sqrt 72 = (template j k : ℝ) / Real.sqrt 72 at h
  exact_mod_cast (div_left_inj₀ (by positivity : Real.sqrt 72 ≠ 0)).mp h

private theorem position_dist (i j : Fin 5) (ne : i ≠ j)
    (skip : ¬ (i = 3 ∧ j = 4 ∨ i = 4 ∧ j = 3)) :
    dist (position i) (position j) = 1 := by
  have table : ∀ i j : Fin 5, i ≠ j → ¬ (i = 3 ∧ j = 4 ∨ i = 4 ∧ j = 3) →
      ∑ k, (template i k - template j k) ^ 2 = 72 := by decide
  have h : ∑ k, ((template i k : ℝ) - template j k) ^ 2 = 72 := by exact_mod_cast table i j ne skip
  apply unit
  change ∑ k, ((template i k : ℝ) / Real.sqrt 72 - template j k / Real.sqrt 72) ^ 2 = 1
  simp_rw [← sub_div, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 72)]
  rw [← Finset.sum_div, h]; norm_num

/-- **Five vertices with a missing edge fit in three dimensions.**
A graph on at most five vertices has a unit-distance embedding in $\mathbb R^3$ if it has
at most four vertices or is missing an edge between distinct vertices.

Source: Erdős, Harary and Tutte (1965), as stated in Chaffee and Noble,
[§2, Lemmas 1, 2 and 4, p. 328](https://ajc.maths.uq.edu.au/download/64/ajc_v64_p327.pdf#page=2),
for the dimensions of a clique and a clique with one edge deleted and monotonicity under
subgraphs. The assertion here is only the resulting embeddability bound. -/
theorem unitEmbedding_three_of_small {V : Type*} [Finite V] (G : SimpleGraph V)
    (hn : Nat.card V ≤ 5) (allowed : Nat.card V ≤ 4 ∨ G ≠ ⊤) : HasUnitEmbedding G 3 := by
  classical
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hn allowed
  by_cases four : Fintype.card V ≤ 4
  · let e := Fintype.equivFin V
    let idx : V ↪ Fin 5 := e.toEmbedding.trans (Fin.castLEEmb (by omega))
    refine ⟨position ∘ idx, position_inj.comp idx.injective,
      fun u v h ↦ position_dist _ _ (idx.injective.ne h.ne) ?_⟩
    have below (x : V) : (idx x).val < 4 := (e x).isLt.trans_le four
    have hu : idx u ≠ 4 := by intro eq; have := below u; rw [eq] at this; contradiction
    have hv : idx v ≠ 4 := by intro eq; have := below v; rw [eq] at this; contradiction
    tauto
  · have size : Fintype.card V = 5 := by omega
    obtain ⟨a, b, ab, no⟩ := G.ne_top_iff_exists_not_adj.mp (allowed.resolve_left four)
    let e := Fintype.equivFinOfCardEq size
    obtain ⟨p, act⟩ := Equiv.Perm.exists_extending_pair _ _
      (Matrix.injective_pair_iff_ne.mpr (e.injective.ne ab))
      (Matrix.injective_pair_iff_ne.mpr (by decide : (3 : Fin 5) ≠ 4))
    let idx := e.trans p
    have ha : idx a = 3 := act 0; have hb : idx b = 4 := act 1
    refine ⟨position ∘ idx, position_inj.comp idx.injective,
      fun u v h ↦ position_dist _ _ (idx.injective.ne h.ne) ?_⟩
    rw [← ha, ← hb]; simp only [idx.injective.eq_iff]; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact no h
    · exact no h.symm

/-! ### Eliminating vertices with at most two neighbors -/

private theorem fresh_for_clique (T P : Finset (E 3)) (hp : P.card ≤ 2)
    (distances : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → dist a b = 1) :
    ∃ x ∉ T, ∀ a ∈ P, dist x a = 1 := by
  classical
  by_cases two : P.card = 2
  · obtain ⟨a, b, ne, eq⟩ := Finset.card_eq_two.mp two; subst P
    obtain ⟨x, hx, xa, xb⟩ :=
      exists_fresh_unit_neighbor a b (distances _ (by simp) _ (by simp) ne) T
    refine ⟨x, hx, ?_⟩; intro p h
    rcases (show p = a ∨ p = b by simpa using h) with rfl | rfl <;> assumption
  · rcases P.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · obtain ⟨x, hx, _⟩ :=
        exists_fresh_unit_neighbor e₁ 0 (unit (by simp [Fin.sum_univ_three, e₁, point])) T
      exact ⟨x, hx, by simp⟩
    · have h1 : dist a (e₁ + a) = 1 := by
        rw [dist_comm, dist_eq_norm, add_sub_cancel_right, ← dist_zero_right]
        exact unit (by simp [Fin.sum_univ_three, e₁, point])
      obtain ⟨x, hx, xa, _⟩ := exists_fresh_unit_neighbor a _ h1 T
      exact ⟨x, hx, fun y hy ↦ (Finset.card_le_one.mp (by omega : P.card ≤ 1) a ha y hy) ▸ xa⟩

-- Complete a set of at most two vertices to a clique. This adds at most one edge and
-- never more edges than vertices of the set, including when the set is empty.
private theorem complete_neighbors {U : Type*} [Finite U] (H : SimpleGraph U) (N : Finset U)
    (htwo : N.card ≤ 2) : ∃ J : SimpleGraph U, H ≤ J ∧
      (∀ a ∈ N, ∀ b ∈ N, a ≠ b → J.Adj a b) ∧ J.edgeSet.ncard ≤ H.edgeSet.ncard + N.card := by
  classical
  let _ := Fintype.ofFinite U
  by_cases two : N.card = 2
  · obtain ⟨a, b, ne, eq⟩ := Finset.card_eq_two.mp two
    refine ⟨H ⊔ edge a b, le_sup_left, ?_, ?_⟩
    · subst N; intro x hx y hy xy; right; apply (edge_adj ..).mpr; refine ⟨?_, xy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    · by_cases adj : H.Adj a b
      · rw [sup_eq_left.mpr ((H.edge_le_iff).mpr (Or.inr adj))]; omega
      · rw [← (H ⊔ edge a b).coe_edgeFinset, ← H.coe_edgeFinset, Set.ncard_coe_finset,
          Set.ncard_coe_finset, two, H.card_edgeFinset_sup_edge adj ne]; omega
  · exact ⟨H, le_rfl, fun a ha b hb h ↦
      (h (Finset.card_le_one.mp (by omega : N.card ≤ 1) a ha b hb)).elim,
      Nat.le_add_right ..⟩

private abbrev Away {V : Type*} (v : V) := ↥(({v} : Set V)ᶜ)

private theorem extend_at {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) (N : Finset (Away v))
    (mem : ∀ y : Away v, y ∈ N ↔ G.Adj v y.val) (sz : N.card ≤ 2)
    (J : SimpleGraph (Away v)) (old : G.induce {v}ᶜ ≤ J)
    (clique : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → J.Adj a b) (emb : HasUnitEmbedding J 3) :
    HasUnitEmbedding G 3 := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨f, inj, edges⟩ := emb
  let P := N.image f; let T := Finset.univ.image f
  have near (a) (ha : a ∈ P) (b) (hb : b ∈ P) (ne : a ≠ b) : dist a b = 1 := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
    exact edges u w (clique _ hu _ hw (fun eq ↦ ne (congrArg f eq)))
  obtain ⟨x, out, meet⟩ := fresh_for_clique T P (Finset.card_image_le.trans sz) near
  let F := fun u : V ↦ if h : u = v then x else f ⟨u, h⟩
  have extn (u : Away v) : F u.val = f u := by simp [F, show u.val ≠ v from u.property]
  have center : F v = x := by simp [F]
  have avoid (u : Away v) : f u ≠ x := fun eq ↦
    out (eq ▸ Finset.mem_image_of_mem f (Finset.mem_univ u))
  refine ⟨F, ?_, ?_⟩
  · intro u w he
    by_cases hu : u = v <;> by_cases hw : w = v
    · exact hu.trans hw.symm
    · subst u; rw [center, extn ⟨w, hw⟩] at he; exact (avoid _ he.symm).elim
    · subst w; rw [center, extn ⟨u, hu⟩] at he; exact (avoid _ he).elim
    · rw [extn ⟨u, hu⟩, extn ⟨w, hw⟩] at he; exact congrArg Subtype.val (inj he)
  · intro u w edge
    by_cases hu : u = v
    · subst u; let y : Away v := ⟨w, edge.ne.symm⟩
      rw [center, extn y]; exact meet _ (Finset.mem_image_of_mem f ((mem y).mpr edge))
    by_cases hw : w = v
    · subst w; let y : Away v := ⟨u, hu⟩
      rw [center, extn y, dist_comm]
      exact meet _ (Finset.mem_image_of_mem f ((mem y).mpr edge.symm))
    rw [extn ⟨u, hu⟩, extn ⟨w, hw⟩]
    exact edges _ _ (old (show (G.induce {v}ᶜ).Adj ⟨u, hu⟩ ⟨w, hw⟩ from edge))

/-- **Graphs with at most eight edges embed at unit distance in three dimensions.**
Every finite simple graph with at most eight edges admits an injective placement in
$\mathbb R^3$ that realizes every edge as a unit segment. Isolated vertices are allowed.

Source: Chaffee and Noble, [Theorem 6 and proof, pp. 328–329](https://ajc.maths.uq.edu.au/download/64/ajc_v64_p327.pdf#page=2). -/
theorem unitEmbedding_three_of_eight_edges {V : Type*} [Finite V] (G : SimpleGraph V)
    (hm : G.edgeSet.ncard ≤ 8) : HasUnitEmbedding G 3 := by
  classical
  let _ := Fintype.ofFinite V
  by_cases small : Fintype.card V ≤ 5
  · apply unitEmbedding_three_of_small G (by simpa only [Nat.card_eq_fintype_card] using small)
    rw [Nat.card_eq_fintype_card]
    by_cases four : Fintype.card V ≤ 4
    · exact Or.inl four
    · right; rintro rfl
      have size : Fintype.card V = 5 := by omega
      rw [← (⊤ : SimpleGraph V).coe_edgeFinset, Set.ncard_coe_finset,
        card_edgeFinset_top_eq_card_choose_two, size] at hm
      contradiction
  have hcount : G.edgeFinset.card ≤ 8 := by
    simpa only [← G.coe_edgeFinset, Set.ncard_coe_finset] using hm
  obtain ⟨v, deg⟩ : ∃ v, G.degree v ≤ 2 := by
    by_contra! no
    have h : ∑ _v : V, 3 ≤ ∑ v, G.degree v := Finset.sum_le_sum (fun v _ ↦ no v)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, G.sum_degrees_eq_twice_card_edges] at h
    change Fintype.card V * 3 ≤ 2 * G.edgeFinset.card at h; omega
  let H := G.induce ({v} : Set V)ᶜ
  let N := Finset.univ.filter (fun u : Away v ↦ G.Adj v u.val)
  have mem (u : Away v) : u ∈ N ↔ G.Adj v u.val := by simp [N]
  have mapped : N.map (Function.Embedding.subtype _) = G.neighborFinset v := by
    ext u; rw [Finset.mem_map, G.mem_neighborFinset]; constructor
    · rintro ⟨w, hw, rfl⟩; exact (mem _).mp hw
    · intro edge; exact ⟨⟨u, edge.ne.symm⟩, (mem _).mpr edge, rfl⟩
  have size : N.card = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, ← mapped, Finset.card_map]
  obtain ⟨J, old, clique, bound⟩ := complete_neighbors H N (size.trans_le deg)
  have pred : H.edgeSet.ncard = G.edgeFinset.card - G.degree v := by
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
    dsimp only [H]
    rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
  rw [pred, size] at bound
  have decrease : Fintype.card (Away v) < Fintype.card V := by
    rw [Fintype.card_compl_set]; simp
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩; omega
  have smaller : Nat.card (Away v) < Nat.card V := by
    simpa only [Nat.card_eq_fintype_card] using decrease
  exact extend_at G v N mem (size.trans_le deg) J old clique
    (unitEmbedding_three_of_eight_edges J (by omega))
termination_by Nat.card V
decreasing_by exact smaller

/-! ### The complete bipartite obstruction -/

-- Place the two parts on circles of squared radius 1/2 in orthogonal coordinate planes.
private noncomputable def parameter (i : ℕ) : ℝ := ((i : ℝ) + 2)⁻¹
private noncomputable def height (i : ℕ) : ℝ := Real.sqrt (1 / 2 - (parameter i) ^ 2)
private noncomputable def leftPoint (i : ℕ) : E 4 := point ![parameter i, height i, 0, 0]
private noncomputable def rightPoint (i : ℕ) : E 4 := point ![0, 0, parameter i, height i]

private theorem parameter_pos (i : ℕ) : 0 < parameter i := by unfold parameter; positivity

private theorem parameter_inj : Function.Injective parameter := by
  intro i j h; unfold parameter at h; exact_mod_cast add_right_cancel (inv_injective h)

private theorem circle_radius (i : ℕ) : (parameter i) ^ 2 + (height i) ^ 2 = 1 / 2 := by
  have low := (parameter_pos i).le
  have high : parameter i ≤ 1 / 2 := by
    unfold parameter; rw [← one_div]; apply one_div_le_one_div_of_le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have prod := mul_nonneg low (sub_nonneg.mpr high)
  have nonneg : 0 ≤ 1 / 2 - (parameter i) ^ 2 := by nlinarith
  rw [height, Real.sq_sqrt nonneg]; ring

private theorem cross_dist (i j : ℕ) : dist (leftPoint i) (rightPoint j) = 1 := by
  apply unit; simp [Fin.sum_univ_four, leftPoint, rightPoint, point]
  nlinarith [circle_radius i, circle_radius j]

private theorem bipartite_upper (m n : ℕ) :
    HasUnitEmbedding (completeBipartiteGraph (Fin m) (Fin n)) 4 := by
  let f : Fin m ⊕ Fin n → E 4 := Sum.elim (fun i ↦ leftPoint i.val) (fun j ↦ rightPoint j.val)
  have apart (i j : ℕ) : leftPoint i ≠ rightPoint j := fun eq ↦ (parameter_pos i).ne'
    (congrArg (fun x : E 4 ↦ x 0) eq)
  refine ⟨f, ?_, ?_⟩
  · rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Fin.ext (parameter_inj (congrArg (fun x : E 4 ↦ x 0) h)))
    · exact (apart _ _ h).elim
    · exact (apart _ _ h.symm).elim
    · exact congrArg Sum.inr (Fin.ext (parameter_inj (congrArg (fun x : E 4 ↦ x 2) h)))
  · rintro (i | i) (j | j) h
    · simp [completeBipartiteGraph] at h
    · exact cross_dist ..
    · exact (dist_comm ..).trans (cross_dist ..)
    · simp [completeBipartiteGraph] at h

/-- **Complete bipartite graphs with at least three vertices per part have dimension four.**
For $m,n\ge3$, the least dimension of an injective unit-distance representation of $K_{m,n}$
is four. Distances on pairs from the same part are unrestricted.

Source: Erdős, Harary and Tutte (1965), as stated in Chaffee and Noble,
[§2, Lemma 3, p. 328](https://ajc.maths.uq.edu.au/download/64/ajc_v64_p327.pdf#page=2). -/
theorem dimension_completeBipartite (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    graphDimension (completeBipartiteGraph (Fin m) (Fin n)) = 4 := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  have upper : HasUnitEmbedding G 4 := bipartite_upper m n
  apply Nat.le_antisymm (Nat.sInf_le (s := {d | HasUnitEmbedding G d}) upper)
  have emb : HasUnitEmbedding G (graphDimension G) :=
    Nat.sInf_mem (s := {d | HasUnitEmbedding G d}) ⟨4, upper⟩
  obtain ⟨f, hf, dist⟩ := emb
  let a : Fin 3 → Fin m ⊕ Fin n := fun i ↦ .inl (Fin.castLE hm i)
  let b : Fin 3 → Fin m ⊕ Fin n := fun i ↦ .inr (Fin.castLE hn i)
  exact geom_bound (f ∘ a) (f ∘ b) (hf.comp (Sum.inl_injective.comp (Fin.castLE_injective hm)))
    (hf.comp (Sum.inr_injective.comp (Fin.castLE_injective hn)))
    (fun i j ↦ dist _ _ (by simp [G, a, b, completeBipartiteGraph]))

/-- **Restriction of a unit-distance embedding to a subgraph.**
If $G$ has a not-necessarily-induced copy in $H$, any dimension admitting an injective
unit-distance placement of $H$ admits one for $G$.

Source: Erdős, Harary and Tutte (1965), as stated in Chaffee and Noble,
[§2, Lemma 4, p. 328](https://ajc.maths.uq.edu.au/download/64/ajc_v64_p327.pdf#page=2), for dimension monotonicity.
Here the restriction is stated for an embedding in a specified dimension. -/
theorem HasUnitEmbedding.of_copy {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {d : ℕ} (h : HasUnitEmbedding H d) (e : SimpleGraph.Copy G H) : HasUnitEmbedding G d := by
  obtain ⟨f, inj, edges⟩ := h
  exact ⟨f ∘ e, inj.comp e.injective, fun u v a ↦ edges _ _ (e.toHom.map_adj a)⟩

private theorem embedding_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (d : ℕ) : HasUnitEmbedding G d ↔ HasUnitEmbedding H d :=
  ⟨(·.of_copy e.symm.toCopy), (·.of_copy e.toCopy)⟩

/-- **Nine is the least edge count in unit-distance dimension four.**
Among finite simple graphs of unit-distance dimension four, the minimum number of edges is nine.

Sources:
- R. F. House (2013) proved the nine-edge minimum, as reported by Chaffee and Noble,
  [§1, p. 327](https://ajc.maths.uq.edu.au/download/64/ajc_v64_p327.pdf#page=1); the proof here follows their
  [Theorem 6, pp. 328–329](https://ajc.maths.uq.edu.au/download/64/ajc_v64_p327.pdf#page=2).
- T. F. Bloom, [Erdős Problems, Problem 1007](https://www.erdosproblems.com/1007),
  for the original question. -/
theorem minEdgesDimensionFourEqNine_holds : minEdgesDimensionFourEqNine := by
  classical
  refine ⟨?_, ?_⟩
  · let G := completeBipartiteGraph (Fin 3) (Fin 3)
    let e := (Fintype.equivFin (Fin 3 ⊕ Fin 3)).symm
    let H := G.comap e
    let iso : H ≃g G := SimpleGraph.Iso.comap e G
    refine ⟨_, H, ?_, ?_⟩
    · have same : {d | HasUnitEmbedding H d} = {d | HasUnitEmbedding G d} :=
        Set.ext (embedding_iso iso)
      unfold graphDimension; rw [same]; exact dimension_completeBipartite 3 3 le_rfl le_rfl
    · rw [← H.coe_edgeFinset, Set.ncard_coe_finset, iso.card_edgeFinset_eq,
        ← Set.ncard_coe_finset, G.coe_edgeFinset]
      change G.edgeSet.encard.toNat = 9; simp [G, encard_edgeSet_completeBipartiteGraph]
  · rintro m ⟨n, G, dim, card⟩; by_contra! small
    have emb := unitEmbedding_three_of_eight_edges G (card.trans_le (by omega))
    have le := Nat.sInf_le (s := {d | HasUnitEmbedding G d}) emb
    change graphDimension G ≤ 3 at le; omega

end MathlibExt.GraphTheory.UnitDistanceDimensionFourEdgesErdosProblem1007Wanted
