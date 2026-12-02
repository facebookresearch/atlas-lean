/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# A square-order family for Erdős Problem 133

On pairs of elements of `Bool × Fin k`, pull back the Boolean matching along each projection.
Take the union of the two pullbacks and keep only edges that change both coordinates. Two flips
in the same coordinate return to the original value, which rules out triangles. For `2 ≤ k`,
if two vertices share a coordinate, flip it and choose a block avoiding both of their values in
the other coordinate. Two nonadjacent vertices sharing neither coordinate have a common
neighbour by taking one matched coordinate from each endpoint.
Each neighbourhood is the union of two strips meeting in one vertex. This gives graphs of
order `(2 * k)^2` and degree `4 * k - 3`, enough to refute the second question without needing
constructions at all large orders.

## References

- T. F. Bloom, *Erdős Problems*, Problem #133, second question.
  https://www.erdosproblems.com/133
- David Hanson and Kathy Seyffarth, *k-saturated graphs of prescribed maximum degree*,
  Congr. Numer. 44 (1984), 169–182 (the historical upper bound).
- The square-order mathematical construction is recorded in `Erdos133.lean`, section
  “The fixed-point-free involution construction”, in `plby/lean-proofs` at commit
  `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`.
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

/-- **Refutation of Erdős Problem 133, second question.** There is a real `K` such that for
arbitrarily large `n` some triangle-free graph on `n` vertices has diameter at most two and
all its degrees are strictly less than `K * √n`.

Source: T. F. Bloom, *Erdős Problems*, Problem #133, second question,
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

end MathlibExt.GraphTheory.TriangleFreeDiameterTwoDegreeErdosProblem133Wanted
