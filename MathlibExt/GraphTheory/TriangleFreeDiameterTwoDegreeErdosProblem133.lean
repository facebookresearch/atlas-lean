/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-!
# The order of the least maximum degree in Erdős Problem 133

On pairs of elements of `Bool × Fin k`, pull back the Boolean matching along each projection.
Take the union of the two pullbacks and keep only edges that change both coordinates. Two flips
in the same coordinate return to the original value, which rules out triangles. For `2 ≤ k`,
if two vertices share a coordinate, flip it and choose a block avoiding both of their values in
the other coordinate. Two nonadjacent vertices sharing neither coordinate have a common
neighbour by taking one matched coordinate from each endpoint.
Each neighbourhood is the union of two strips meeting in one vertex, giving order
`(2 * k)^2` and degree `4 * k - 3`. Adding at most one independent twin per base vertex
covers the orders from `4 * k ^ 2` through `8 * k ^ 2` for `2 ≤ k`. The intervals for
successive `k` overlap starting at `k = 3`, covering every order `n ≥ 36`. The `k = 2`
interval ends at `32`, so it does not cover orders `33` through `35`. The lower bound counts
the vertices reachable from a fixed vertex in at most two steps.

The first question is expressed as two-sided bounds for every sufficiently large order instead
of defining the extremal function `f`. The edge-or-common-neighbour condition on distinct
vertices expresses diameter at most two. For a triangle-free graph on `n ≥ 3` vertices it
expresses diameter exactly two: the graph is not complete, so some pair is not adjacent.

## References

- P. Erdős, *Some old and new problems in various branches of combinatorics*,
  Discrete Math. 165–166 (1997), 227–231. https://doi.org/10.1016/S0012-365X(96)00173-2
- T. F. Bloom, *Erdős Problems*, Problem #133, https://www.erdosproblems.com/133.
- UnsolvedMath record UM-30006734 (`EP-133`), dataset `ulamai/UnsolvedMath` v1.8.0, CC BY 4.0.
  https://huggingface.co/datasets/ulamai/UnsolvedMath/tree/d371ee917ac9647fbb06cd6fc529deec6f3dda82
- Compare Formal Conjectures, `FormalConjectures/ErdosProblems/133.lean`,
  `Erdos133.erdos_133.variants.isTheta`, which states the order of growth using `f` and
  `G.diam = 2`. No code from Formal Conjectures is imported.
  https://github.com/google-deepmind/formal-conjectures/blob/c6ed9003eae3683c41ecf9834e6c5f5d44d1b48d/FormalConjectures/ErdosProblems/133.lean
- D. Hanson and K. Seyffarth, *k-saturated graphs of prescribed maximum degree*,
  Proc. 13th Manitoba Conf. on Numerical Mathematics and Computing (Winnipeg, 1983),
  Congr. Numer. 42 (1984), MR 753499, Zbl 0544.05039. https://zbmath.org/3865320
- Z. Füredi and Á. Seress, *Maximal triangle-free graphs with restrictions on the degrees*,
  J. Graph Theory 18 (1994), 11–24. https://doi.org/10.1002/jgt.3190180103
- The square-order construction and the first-question proof follow the mathematical arguments
  in `plby/lean-proofs` at commit `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`:
  “The fixed-point-free involution construction” for the base graph, “The Moore lower bound”
  for the two-step count, and “A controlled vertex duplication” and
  “An upper-bound model at every sufficiently large order” for the upper bound.
  The duplication is expressed here by reduction modulo the base order rather than a sum type.
  https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos133.lean
-/

namespace MathlibExt.GraphTheory

open SimpleGraph

private abbrev flipBlock {k : ℕ} (a : Bool × Fin k) : Bool × Fin k := (!a.1, a.2)

private theorem flipBlock_twice {k : ℕ} (a : Bool × Fin k) : flipBlock (flipBlock a) = a :=
  Prod.ext (Bool.not_not _) rfl

-- Each index supports a copy of the single edge on the two Boolean values.
private def blockMatching (k : ℕ) : SimpleGraph (Bool × Fin k) :=
  (⊤ : SimpleGraph Bool).boxProd (⊥ : SimpleGraph (Fin k))

private theorem blockMatching_adj {k : ℕ} {a b : Bool × Fin k} :
    (blockMatching k).Adj a b ↔ b = flipBlock a := by
  simp only [blockMatching, boxProd_adj, top_adj, bot_adj, false_and, or_false,
    flipBlock, Prod.ext_iff, Bool.eq_not_iff]
  exact ⟨fun ⟨hb, hi⟩ => ⟨hb.symm, hi.symm⟩, fun ⟨hb, hi⟩ => ⟨hb.symm, hi.symm⟩⟩

private theorem flipBlock_ne_self {k : ℕ} (a : Bool × Fin k) : flipBlock a ≠ a :=
  (blockMatching_adj.mpr (rfl : flipBlock a = flipBlock a)).ne.symm

/-- **Boolean flip graph.** Vertices are pairs of elements of `Bool × Fin k`. An edge flips
one coordinate's Boolean entry, leaving its index in `Fin k` fixed, and changes the other
coordinate to any different element of `Bool × Fin k`. -/
public def flipGrid (k : ℕ) : SimpleGraph ((Bool × Fin k) × (Bool × Fin k)) :=
  let matching := blockMatching k
  let complete : SimpleGraph (Bool × Fin k) := ⊤
  (matching.comap Prod.fst ⊔ matching.comap Prod.snd) ⊓
    (complete.comap Prod.fst ⊓ complete.comap Prod.snd)

/-- **Adjacency in the Boolean flip graph.** One coordinate changes by Boolean negation alone
and the other differs from its starting value. -/
public theorem flipGrid_adj_iff {k : ℕ} {x y : (Bool × Fin k) × (Bool × Fin k)} :
    (flipGrid k).Adj x y ↔
      (y.1 = (!x.1.1, x.1.2) ∧ y.2 ≠ x.2) ∨ (y.2 = (!x.2.1, x.2.2) ∧ y.1 ≠ x.1) := by
  simp only [flipGrid, inf_adj, sup_adj, comap_adj, blockMatching_adj, top_adj]
  constructor
  · rintro ⟨h | h, h₁, h₂⟩
    · exact Or.inl ⟨h, h₂.symm⟩
    · exact Or.inr ⟨h, h₁.symm⟩
  · rintro (⟨h, h₂⟩ | ⟨h, h₁⟩)
    · refine ⟨Or.inl h, ?_, h₂.symm⟩
      rw [h]
      exact (flipBlock_ne_self x.1).symm
    · refine ⟨Or.inr h, h₁.symm, ?_⟩
      rw [h]
      exact (flipBlock_ne_self x.2).symm

private theorem adj_coordinates_ne {k : ℕ} {x y : (Bool × Fin k) × (Bool × Fin k)}
    (h : (flipGrid k).Adj x y) : y.1 ≠ x.1 ∧ y.2 ≠ x.2 := by
  have hc := (inf_adj _ _ x y).mp h |>.2
  simpa only [inf_adj, comap_adj, top_adj, ne_comm] using hc

/-- **The Boolean flip graph is triangle-free.** A triangle would require two flips in the
same coordinate, forcing equality in that coordinate on the third edge. -/
public theorem flipGrid_cliqueFree (k : ℕ) : (flipGrid k).CliqueFree 3 := by
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hs
  have hzx := hxz.symm
  have hxy' := adj_coordinates_ne hxy
  have hyz' := adj_coordinates_ne hyz
  have hzx' := adj_coordinates_ne hzx
  have edge {a b : (Bool × Fin k) × (Bool × Fin k)} (h : (flipGrid k).Adj a b) :
      b.1 = flipBlock a.1 ∨ b.2 = flipBlock a.2 :=
    (flipGrid_adj_iff.mp h).imp And.left And.left
  have twice {a b c : Bool × Fin k} (hab : b = flipBlock a) (hbc : c = flipBlock b) :
      c = a := by rw [hbc, hab, flipBlock_twice]
  rcases edge hxy with h₁ | h₁ <;> rcases edge hyz with h₂ | h₂ <;>
    rcases edge hzx with h₃ | h₃ <;> first
    | exact hzx'.1 (twice h₁ h₂).symm
    | exact hxy'.1 (twice h₂ h₃).symm
    | exact hyz'.1 (twice h₃ h₁).symm
    | exact hzx'.2 (twice h₁ h₂).symm
    | exact hxy'.2 (twice h₂ h₃).symm
    | exact hyz'.2 (twice h₃ h₁).symm

-- A block alphabet of size at least four has an element outside any pair.
private theorem exists_block_ne_both {k : ℕ} (hk : 2 ≤ k) (a b : Bool × Fin k) :
    ∃ c, c ≠ a ∧ c ≠ b := by
  let s : Finset (Bool × Fin k) := {a, b}
  have hs : s.card ≤ 2 := by
    simpa only [s, Finset.card_singleton] using Finset.card_insert_le a ({b} : Finset _)
  have hlt : s.card < (Finset.univ : Finset (Bool × Fin k)).card := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨c, by simpa [s] using hc⟩

/-- **The Boolean flip graph has diameter at most two for `2 ≤ k`.** Every pair of vertices is
adjacent or has a common neighbour. -/
public theorem flipGrid_adj_or_exists_common_neighbor {k : ℕ} (hk : 2 ≤ k)
    (x y : (Bool × Fin k) × (Bool × Fin k)) :
    (flipGrid k).Adj x y ∨ ∃ z, (flipGrid k).Adj x z ∧ (flipGrid k).Adj z y := by
  have common {z} (hx : (flipGrid k).Adj x z) (hy : (flipGrid k).Adj y z) :
      ∃ w, (flipGrid k).Adj x w ∧ (flipGrid k).Adj w y := ⟨z, hx, hy.symm⟩
  by_cases h₁ : x.1 = y.1
  · obtain ⟨b, hx, hy⟩ := exists_block_ne_both hk x.2 y.2
    refine Or.inr (common (z := (flipBlock x.1, b)) ?_ ?_)
    · exact flipGrid_adj_iff.mpr (Or.inl ⟨rfl, hx⟩)
    · exact flipGrid_adj_iff.mpr (Or.inl ⟨congrArg flipBlock h₁, hy⟩)
  by_cases h₂ : x.2 = y.2
  · obtain ⟨b, hx, hy⟩ := exists_block_ne_both hk x.1 y.1
    refine Or.inr (common (z := (b, flipBlock x.2)) ?_ ?_)
    · exact flipGrid_adj_iff.mpr (Or.inr ⟨rfl, hx⟩)
    · exact flipGrid_adj_iff.mpr (Or.inr ⟨congrArg flipBlock h₂, hy⟩)
  by_cases hxy : (flipGrid k).Adj x y
  · exact Or.inl hxy
  have hx : flipBlock y.1 ≠ x.1 := fun h =>
    hxy ((flipGrid_adj_iff.mpr (Or.inl ⟨h.symm, h₂⟩)).symm)
  have hy : flipBlock x.2 ≠ y.2 := fun h =>
    hxy (flipGrid_adj_iff.mpr (Or.inr ⟨h.symm, Ne.symm h₁⟩))
  refine Or.inr (common (z := (flipBlock y.1, flipBlock x.2)) ?_ ?_)
  · exact flipGrid_adj_iff.mpr (Or.inr ⟨rfl, hx⟩)
  · exact flipGrid_adj_iff.mpr (Or.inl ⟨rfl, hy⟩)

/-- **Degree in the Boolean flip graph.** The two neighbour strips have `2 * k - 1` entries each
and meet in one entry, so each vertex has `4 * k - 3` neighbours. -/
public theorem flipGrid_ncard_neighborSet {k : ℕ} (x : (Bool × Fin k) × (Bool × Fin k)) :
    ((flipGrid k).neighborSet x).ncard = 4 * k - 3 := by
  classical
  let s := ({flipBlock x.1} : Finset _) ×ˢ (Finset.univ.erase x.2)
  let t := (Finset.univ.erase x.1) ×ˢ ({flipBlock x.2} : Finset _)
  have hst : (flipGrid k).neighborFinset x = s ∪ t := by
    ext y
    simp only [s, t, mem_neighborFinset, flipGrid_adj_iff, Finset.mem_union, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true, flipBlock]
    exact or_congr Iff.rfl and_comm
  have hi : s ∩ t = {(flipBlock x.1, flipBlock x.2)} := by
    refine Finset.ext fun y => ?_
    simp only [s, t, Finset.mem_inter, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => Prod.ext h.1.1 h.2.2, fun h => by
      subst y
      exact ⟨⟨rfl, flipBlock_ne_self x.2⟩, ⟨flipBlock_ne_self x.1, rfl⟩⟩⟩
  have hs : s.card = 2 * k - 1 := by
    dsimp only [s]
    rw [Finset.card_product, Finset.card_singleton, one_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have ht : t.card = 2 * k - 1 := by
    dsimp only [t]
    rw [Finset.card_product, Finset.card_singleton, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hcard := Finset.card_union_add_card_inter s t
  rw [hi, Finset.card_singleton, hs, ht] at hcard
  rw [ncard_neighborSet, ← card_neighborFinset_eq_degree, hst]
  have hk := x.1.2.isLt
  omega

-- In the order interval [m, 2m], reduction modulo m keeps every base vertex and adds at most
-- one extra copy. The quotient distinguishes the two copies.
private def twinProjection {n m : ℕ} (hm : 0 < m) (x : Fin n) : Fin m :=
  ⟨x.val % m, Nat.mod_lt _ hm⟩

private theorem twinProjection_surjective {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    Function.Surjective (twinProjection (n := n) hm) := by
  intro v
  exact ⟨⟨v.val, v.isLt.trans_le hmn⟩, Fin.ext (Nat.mod_eq_of_lt v.isLt)⟩

private theorem card_twinProjection_le {n m : ℕ} (hm : 0 < m) (hnm : n ≤ 2 * m)
    (s : Finset (Fin n)) (t : Finset (Fin m))
    (h : Set.MapsTo (twinProjection (n := n) hm) (↑s) (↑t)) :
    s.card ≤ 2 * t.card := by
  let f (v : Fin n) : Fin m × Fin 2 :=
    (twinProjection hm v, ⟨v.val / m, (Nat.div_lt_iff_lt_mul hm).2 (v.isLt.trans_le hnm)⟩)
  have hinj : Function.Injective f := by
    intro x y hxy
    have hmod := congrArg (fun p : Fin m × Fin 2 => p.1.val) hxy
    have hdiv := congrArg (fun p : Fin m × Fin 2 => p.2.val) hxy
    change x.val % m = y.val % m at hmod
    change x.val / m = y.val / m at hdiv
    apply Fin.ext
    rw [← Nat.div_add_mod x.val m, hdiv, hmod, Nat.div_add_mod]
  calc
    s.card ≤ (t ×ˢ (Finset.univ : Finset (Fin 2))).card := by
      apply Finset.card_le_card_of_injOn f _ hinj.injOn
      intro v hv
      exact Finset.mem_product.mpr ⟨h hv, Finset.mem_univ _⟩
    _ = 2 * t.card := by simp [Finset.card_product, Nat.mul_comm]

/-- **The Boolean flip construction with independent twins.** For `2 ≤ k` and
`4 * k ^ 2 ≤ n ≤ 8 * k ^ 2`, adding at most one independent twin per base vertex gives a
triangle-free graph on `n` vertices of diameter at most two and maximum degree at most
`2 * (4 * k - 3)`. -/
public theorem exists_flipGrid_with_twins {k n : ℕ} (hk : 2 ≤ k)
    (hlo : 4 * k ^ 2 ≤ n) (hhi : n ≤ 8 * k ^ 2) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      (∀ x y, x ≠ y → G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y) ∧
      ∀ v, (G.neighborSet v).ncard ≤ 2 * (4 * k - 3) := by
  classical
  let m := 4 * k ^ 2
  have hm : 0 < m := by dsimp [m]; positivity
  have hnm : n ≤ 2 * m := by simpa [m, ← Nat.mul_assoc] using hhi
  let e : Fin m ≃ (Bool × Fin k) × (Bool × Fin k) :=
    (Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, m]
      ring)).symm
  let π : Fin n → Fin m := twinProjection hm
  let H := (flipGrid k).comap e
  have hfree : H.CliqueFree 3 :=
    (flipGrid_cliqueFree k).comap ⟨(Iso.comap e (flipGrid k)).toCopy⟩
  refine ⟨H.comap π, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hs
    exact hfree _ (is3Clique_triple_iff.mpr
      ⟨comap_adj.mp hxy, comap_adj.mp hxz, comap_adj.mp hyz⟩)
  · intro x y _
    -- The base property includes equal images, so a pair of twins also has a common neighbour.
    rcases flipGrid_adj_or_exists_common_neighbor hk (e (π x)) (e (π y)) with h | ⟨z, hx, hy⟩
    · exact Or.inl h
    · obtain ⟨w, hw⟩ := twinProjection_surjective hm hlo (e.symm z)
      have hew : e (π w) = z := by simp [π, hw]
      exact Or.inr ⟨w, by simpa only [comap_adj, H, hew] using hx,
        by simpa only [comap_adj, H, hew] using hy⟩
  · intro v
    have hdegree : (H.neighborFinset (π v)).card = 4 * k - 3 := by
      rw [card_neighborFinset_eq_degree, ← (Iso.comap e (flipGrid k)).degree_eq (π v),
        ← ncard_neighborSet, Iso.comap_apply, flipGrid_ncard_neighborSet]
    rw [ncard_neighborSet, ← card_neighborFinset_eq_degree, ← hdegree]
    apply card_twinProjection_le hm hnm
    intro w hw
    exact (mem_neighborFinset _ _ _).mpr (comap_adj.mp ((mem_neighborFinset _ _ _).mp hw))

-- A vertex, its neighbours, and their neighbours cover the graph. Counting with repetition
-- gives a sufficient bound without needing to subtract the edge back to the starting vertex.
private theorem card_le_twoStep_degree_bound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n)
    (hdiam : ∀ x y, x ≠ y → G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y) :
    n ≤ 1 + G.maxDegree + G.maxDegree ^ 2 := by
  let s := G.neighborFinset v
  let t := s.biUnion (fun w => G.neighborFinset w)
  have hcover : (Finset.univ : Finset (Fin n)) = insert v (s ∪ t) := by
    ext w
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_union]
    by_cases h : v = w
    · exact Or.inl h.symm
    right
    rcases hdiam v w h with h | ⟨z, hz, hzw⟩
    · exact Or.inl ((G.mem_neighborFinset v w).mpr h)
    · exact Or.inr (Finset.mem_biUnion.mpr
        ⟨z, (G.mem_neighborFinset v z).mpr hz, (G.mem_neighborFinset z w).mpr hzw⟩)
  have hs : s.card ≤ G.maxDegree := G.degree_le_maxDegree v
  have ht : t.card ≤ G.maxDegree ^ 2 := by
    calc
      t.card ≤ ∑ w ∈ s, (G.neighborFinset w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ s, G.maxDegree := Finset.sum_le_sum fun w _ => G.degree_le_maxDegree w
      _ = s.card * G.maxDegree := by simp
      _ ≤ G.maxDegree ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right G.maxDegree hs
  calc
    n = (insert v (s ∪ t)).card := by rw [← hcover, Finset.card_univ, Fintype.card_fin]
    _ ≤ 1 + (s.card + t.card) := by
      have hi := Finset.card_insert_le v (s ∪ t)
      have hu := Finset.card_union_le s t
      omega
    _ ≤ 1 + G.maxDegree + G.maxDegree ^ 2 := by omega

end MathlibExt.GraphTheory

namespace MathlibExt.GraphTheory.TriangleFreeDiameterTwoDegreeErdosProblem133Wanted

open Filter SimpleGraph

@[expose] public section

/-- Erdős Problem 133, second question: `f(n)/√n → ∞`, where `f(n)` is the least maximum degree of
a triangle-free graph on `n` vertices with diameter `2`; that is, for every `K` and all large
`n`, every triangle-free graph on `n` vertices in which any two distinct vertices are adjacent or
have a common neighbour has a vertex of degree at least `K √n`. -/
def triangleFreeDiameterTwoDegreeSuperSqrt : Prop :=
  ∀ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
    (∀ x y, x ≠ y → G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y) →
      ∃ v, K * Real.sqrt n ≤ (G.neighborSet v).ncard

end

/-- **Negation of Erdős Problem 133, second question, as a statement.** There is a real `K` such
that for arbitrarily large `n` some triangle-free graph on `n` vertices has diameter at most two and
all its degrees are strictly less than `K * √n`.

The negative answer is due to D. Hanson and K. Seyffarth (1984): their triangle-free graphs of
diameter at most two have maximum degree `O(√n)`, and Bloom records their bound as `√2 + o(1)` times
`√n`.

Sources: D. Hanson and K. Seyffarth, *k-saturated graphs of prescribed maximum degree*, Congr.
Numer. 42 (1984), 169–182; T. F. Bloom, *Erdős Problems*, Problem #133, second question,
https://www.erdosproblems.com/133. -/
public theorem triangleFreeDiameterTwoDegreeSuperSqrt_refuted :
    ¬ triangleFreeDiameterTwoDegreeSuperSqrt := by
  classical
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h 3)
  let k := N + 2
  let n := (2 * k) ^ 2
  have hk : 2 ≤ k := by omega
  have hn : N ≤ n := by
    calc
      N ≤ 2 * k := by omega
      _ ≤ n := by simpa [n, pow_two] using Nat.le_mul_of_pos_left (2 * k) (by omega : 0 < 2 * k)
  let e : Fin n ≃ (Bool × Fin k) × (Bool × Fin k) :=
    (Fintype.equivFinOfCardEq (by simp [n, pow_two])).symm
  let G : SimpleGraph (Fin n) := (flipGrid k).comap e
  have hfree : G.CliqueFree 3 :=
    (flipGrid_cliqueFree k).comap ⟨(Iso.comap e (flipGrid k)).toCopy⟩
  have hdiam (x y : Fin n) (_ : x ≠ y) : G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y := by
    rcases flipGrid_adj_or_exists_common_neighbor hk (e x) (e y) with h | ⟨z, hx, hy⟩
    · exact Or.inl (comap_adj.mpr h)
    · refine Or.inr ⟨e.symm z, comap_adj.mpr ?_, comap_adj.mpr ?_⟩
      · simpa only [Equiv.apply_symm_apply] using hx
      · simpa only [Equiv.apply_symm_apply] using hy
  obtain ⟨v, hv⟩ := hN n hn G hfree hdiam
  have hv' : (G.neighborSet v).ncard = 4 * k - 3 := by
    rw [ncard_neighborSet, ← (Iso.comap e (flipGrid k)).degree_eq v,
      ← ncard_neighborSet, Iso.comap_apply, flipGrid_ncard_neighborSet]
  have hsqrt : Real.sqrt n = 2 * (k : ℝ) := by
    rw [show (n : ℝ) = (2 * (k : ℝ)) ^ 2 by simp [n], Real.sqrt_sq (by positivity)]
  have hle : ((G.neighborSet v).ncard : ℝ) ≤ 4 * (k : ℝ) := by
    exact_mod_cast (hv'.trans_le (Nat.sub_le _ _))
  rw [hsqrt] at hv
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  linarith

@[expose] public section

/-- Erdős Problem 133, first question (order of growth): `f(n) = Θ(√n)`, where `f(n)` is the least
maximum degree of a triangle-free graph on `n` vertices with diameter `2`; that is, there are
`c, C > 0` such that for all large `n` every triangle-free graph on `n` vertices in which any two
distinct vertices are adjacent or have a common neighbour has a vertex of degree at least `c √n`,
and some such graph has all degrees at most `C √n`. -/
def triangleFreeDiameterTwoDegreeOrderSqrt : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
      (∀ x y, x ≠ y → G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y) →
        ∃ v, c * Real.sqrt n ≤ (G.neighborSet v).ncard) ∧
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      (∀ x y, x ≠ y → G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y) ∧
        ∀ v, ((G.neighborSet v).ncard : ℝ) ≤ C * Real.sqrt n

end

/-- **Erdős Problem 133, first question, as a statement.** There exist `c, C > 0` such that for
every sufficiently large order `n`, every triangle-free graph on `n` vertices of diameter at most
two has a vertex of degree at least `c * √n`, and some such graph has all degrees at most `C * √n`.

Source: T. F. Bloom, *Erdős Problems*, Problem #133, first question,
https://www.erdosproblems.com/133, following Erdős's 1997 paper. Bloom records the Moore bound
`n ≤ d ^ 2 + 1` for maximum degree `d`, which gives `f(n) ≥ (1 - o(1)) * √n`, where `f(n)` is the
least maximum degree of a triangle-free graph on `n` vertices with diameter `2`, and attributes
sharper upper estimates to Hanson–Seyffarth (`√2 + o(1)` times `√n`) and Füredi–Seress
(`2 / √3 + o(1)` times `√n`). -/
public theorem triangleFreeDiameterTwoDegreeOrderSqrt_holds :
    triangleFreeDiameterTwoDegreeOrderSqrt := by
  classical
  refine ⟨1 / 2, 4, by norm_num, by norm_num, eventually_atTop.mpr ⟨36, ?_⟩⟩
  intro n hn
  constructor
  · intro G _ hdiam
    let v₀ : Fin n := ⟨0, by omega⟩
    let : Nonempty (Fin n) := ⟨v₀⟩
    have hcard := card_le_twoStep_degree_bound G v₀ hdiam
    have hD : 1 ≤ G.maxDegree := by
      by_contra! h
      have hzero : G.maxDegree = 0 := by omega
      simp [hzero] at hcard
      omega
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hcard' : (n : ℝ) ≤ 1 + (G.maxDegree : ℝ) + (G.maxDegree : ℝ) ^ 2 := by
      exact_mod_cast hcard
    have hD' : (1 : ℝ) ≤ G.maxDegree := by exact_mod_cast hD
    have hsq : (G.maxDegree : ℝ) ≤ (G.maxDegree : ℝ) ^ 2 := by
      simpa only [pow_two, one_mul] using
        mul_le_mul_of_nonneg_right hD' (show (0 : ℝ) ≤ G.maxDegree by positivity)
    have hsqrt : Real.sqrt n ≤ 2 * (G.maxDegree : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    refine ⟨v, ?_⟩
    rw [ncard_neighborSet, ← hv]
    linarith
  · -- From `k = 3` onward, the intervals for consecutive values of `k` overlap.
    let k := (n / 4).sqrt
    have hk : 3 ≤ k := Nat.le_sqrt'.mpr (by dsimp; omega)
    have hlo : 4 * k ^ 2 ≤ n := by
      have h := Nat.sqrt_le' (n / 4)
      change k ^ 2 ≤ n / 4 at h
      omega
    have hhi : n ≤ 8 * k ^ 2 := by
      have h := Nat.lt_succ_sqrt' (n / 4)
      change n / 4 < (k + 1) ^ 2 at h
      have hnext : n < 4 * (k + 1) ^ 2 := by omega
      have hgap : 4 * (k + 1) ^ 2 ≤ 8 * k ^ 2 := by
        have hmul := Nat.mul_le_mul_right k hk
        nlinarith
      exact hnext.le.trans hgap
    obtain ⟨G, hfree, hdiam, hdegree⟩ := exists_flipGrid_with_twins (by omega : 2 ≤ k) hlo hhi
    refine ⟨G, hfree, hdiam, fun v => ?_⟩
    have hlo' : 4 * (k : ℝ) ^ 2 ≤ n := by exact_mod_cast hlo
    have hsqrt : 2 * (k : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by nlinarith)
    have hdegree' : ((G.neighborSet v).ncard : ℝ) ≤ 8 * (k : ℝ) := by
      exact_mod_cast (show (G.neighborSet v).ncard ≤ 8 * k from (hdegree v).trans (by omega))
    linarith

end MathlibExt.GraphTheory.TriangleFreeDiameterTwoDegreeErdosProblem133Wanted
