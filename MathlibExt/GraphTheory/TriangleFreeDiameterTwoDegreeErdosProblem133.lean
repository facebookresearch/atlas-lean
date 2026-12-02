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
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# A square-order family for Erdős Problem 133

On pairs of elements of `Bool × Fin k`, join two vertices if one coordinate is obtained by
flipping its Boolean entry and the other coordinate changes. Two flips in the same coordinate
return to the original value, which rules out triangles. For `2 ≤ k`, a second index in `Fin k`
provides a common neighbour when just one coordinate is flipped and the other is unchanged.
Each neighbourhood is the union of two strips meeting in one vertex. This gives graphs of
order `(2 * k)^2` and degree `4 * k - 3`, enough to refute the second question without needing
constructions at all large orders.

## References

- T. F. Bloom, *Erdős Problems*, Problem #133, second question.
  https://www.erdosproblems.com/133
- David Hanson and Kathy Seyffarth, *k-saturated graphs of prescribed maximum degree*,
  Congr. Numer. 44 (1984), 169–182 (the historical upper bound).
- The alternative construction used here is the square-order part of `Erdos133.lean`,
  section “The fixed-point-free involution construction”, in `plby/lean-proofs` at commit
  `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`.
  https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos133.lean
-/

namespace MathlibExt.GraphTheory

open SimpleGraph

private def flip {k : ℕ} (a : Bool × Fin k) : Bool × Fin k := (!a.1, a.2)

@[simp] private theorem flip_flip {k : ℕ} (a : Bool × Fin k) : flip (flip a) = a := by
  cases a
  simp [flip]

private theorem flip_ne {k : ℕ} (a : Bool × Fin k) : flip a ≠ a := by
  rcases a with ⟨b, i⟩
  cases b <;> simp [flip]

private theorem eq_flip_iff {k : ℕ} {a b : Bool × Fin k} :
    a = flip b ↔ b = flip a := by
  constructor <;> rintro rfl <;> simp

/-- **Boolean flip graph.** Vertices are pairs of elements of `Bool × Fin k`. An edge flips
one coordinate's Boolean entry, leaving its index in `Fin k` fixed, and changes the other
coordinate to any different element of `Bool × Fin k`. -/
public def flipGrid (k : ℕ) : SimpleGraph ((Bool × Fin k) × (Bool × Fin k)) where
  Adj x y := (y.1 = flip x.1 ∧ y.2 ≠ x.2) ∨ (y.2 = flip x.2 ∧ y.1 ≠ x.1)
  symm := ⟨by
    intro x y h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
    · exact Or.inl ⟨eq_flip_iff.mp h₁, Ne.symm h₂⟩
    · exact Or.inr ⟨eq_flip_iff.mp h₂, Ne.symm h₁⟩⟩
  loopless := ⟨by
    intro x h
    exact h.elim (fun h => h.2 rfl) (fun h => h.2 rfl)⟩

/-- **Adjacency in the Boolean flip graph.** One coordinate changes by Boolean negation alone
and the other differs from its starting value. -/
public theorem flipGrid_adj_iff {k : ℕ} {x y : (Bool × Fin k) × (Bool × Fin k)} :
    (flipGrid k).Adj x y ↔
      (y.1 = (!x.1.1, x.1.2) ∧ y.2 ≠ x.2) ∨ (y.2 = (!x.2.1, x.2.2) ∧ y.1 ≠ x.1) :=
  Iff.rfl

private theorem adj_coordinates_ne {k : ℕ} {x y : (Bool × Fin k) × (Bool × Fin k)}
    (h : (flipGrid k).Adj x y) : y.1 ≠ x.1 ∧ y.2 ≠ x.2 := by
  rcases flipGrid_adj_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
  · exact ⟨h₁ ▸ flip_ne x.1, h₂⟩
  · exact ⟨h₁, h₂ ▸ flip_ne x.2⟩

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
      b.1 = flip a.1 ∨ b.2 = flip a.2 :=
    (flipGrid_adj_iff.mp h).imp And.left And.left
  rcases edge hxy with h₁ | h₁ <;> rcases edge hyz with h₂ | h₂ <;>
    rcases edge hzx with h₃ | h₃ <;> grind only [flip_flip]

-- A spare index lies outside the two-element orbit of a block.
private theorem exists_outside_flip {k : ℕ} (hk : 2 ≤ k) (a : Bool × Fin k) :
    ∃ b, b ≠ a ∧ b ≠ flip a := by
  let _ : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨j, hj⟩ := exists_ne a.2
  exact ⟨(a.1, j), fun h => hj (congrArg Prod.snd h), fun h => hj (congrArg Prod.snd h)⟩

/-- **The Boolean flip graph has diameter at most two for `2 ≤ k`.** Every pair of vertices is
adjacent or has a common neighbour. -/
public theorem flipGrid_adj_or_exists_common_neighbor {k : ℕ} (hk : 2 ≤ k)
    (x y : (Bool × Fin k) × (Bool × Fin k)) :
    (flipGrid k).Adj x y ∨ ∃ z, (flipGrid k).Adj x z ∧ (flipGrid k).Adj z y := by
  have left {a b : (Bool × Fin k) × (Bool × Fin k)} (h₁ : b.1 = flip a.1) (h₂ : b.2 ≠ a.2) :
      (flipGrid k).Adj a b := flipGrid_adj_iff.mpr (Or.inl ⟨h₁, h₂⟩)
  have right {a b : (Bool × Fin k) × (Bool × Fin k)} (h₂ : b.2 = flip a.2) (h₁ : b.1 ≠ a.1) :
      (flipGrid k).Adj a b := flipGrid_adj_iff.mpr (Or.inr ⟨h₂, h₁⟩)
  by_cases h₁ : y.1 = flip x.1
  · by_cases hs : y.2 = x.2
    · obtain ⟨b, hbx, hby⟩ := exists_outside_flip hk x.1
      exact Or.inr ⟨(b, flip x.2), right rfl hbx, (right (congrArg flip hs.symm)
        (h₁.symm ▸ hby)).symm⟩
    · exact Or.inl (left h₁ hs)
  · by_cases h₂ : y.2 = flip x.2
    · by_cases hs : y.1 = x.1
      · obtain ⟨b, hbx, hby⟩ := exists_outside_flip hk x.2
        exact Or.inr ⟨(flip x.1, b), left rfl hbx, (left (congrArg flip hs.symm)
          (h₂.symm ▸ hby)).symm⟩
      · exact Or.inl (right h₂ hs)
    · refine Or.inr ⟨(flip x.1, flip y.2), left rfl ?_, right (flip_flip _).symm h₁⟩
      exact fun h => h₂ (eq_flip_iff.mp h.symm)

/-- **Degree in the Boolean flip graph.** The two neighbour strips have `2 * k - 1` entries each
and meet in one entry, so each vertex has `4 * k - 3` neighbours. -/
public theorem flipGrid_ncard_neighborSet {k : ℕ} (x : (Bool × Fin k) × (Bool × Fin k)) :
    ((flipGrid k).neighborSet x).ncard = 4 * k - 3 := by
  classical
  let s := ({flip x.1} : Finset _) ×ˢ (Finset.univ.erase x.2)
  let t := (Finset.univ.erase x.1) ×ˢ ({flip x.2} : Finset _)
  have hst : (flipGrid k).neighborFinset x = s ∪ t := by
    ext y
    simp only [s, t, mem_neighborFinset, flipGrid_adj_iff, Finset.mem_union, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true, flip]
    exact or_congr Iff.rfl and_comm
  have hi : s ∩ t = {(flip x.1, flip x.2)} := by
    refine Finset.ext fun y => ?_
    simp only [s, t, Finset.mem_inter, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => Prod.ext h.1.1 h.2.2, fun h => by
      subst y
      exact ⟨⟨rfl, flip_ne x.2⟩, ⟨flip_ne x.1, rfl⟩⟩⟩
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
