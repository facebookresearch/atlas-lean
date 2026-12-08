/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Floor.Semiring
public import MathlibExt.Combinatorics.SimpleGraph.BipartiteUniqueNeighbor

import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Distance of binary expander codes

A right vertex adjacent to exactly one point in the support of a binary word has syndrome `1`.
Consequently a nonzero codeword cannot have support in the size range in which the graph has a
unique right neighbor. The existing bipartite incidence bound gives the sufficient condition
that a left set have more than half as many neighbors as incident edges.

## References

* M. Sipser and D. A. Spielman, *Expander Codes*, IEEE Transactions on Information Theory 42(6)
  (1996), pp. 1710–1722.
* V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*]
  (https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
  26 August 2025 draft, Definition 11.3.3, Lemma 11.3.4 and Theorem 11.3.6.
-/

namespace Cslib.CodingTheory

open Finset

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (L R : Finset V)

/-- The binary parity-check matrix of a graph with left coordinates `L` and right checks `R`.
The entry in row `v` and column `u` is `1` exactly when `u` is adjacent to `v`. -/
def expanderParityCheck : Matrix ↥R ↥L (ZMod 2) :=
  fun v u => if G.Adj (u : V) (v : V) then 1 else 0

/-- **Binary expander code.** A word on the left vertices is a codeword when its sum on the
neighbors of each right vertex is zero in $\mathbb F_2$. This definition imposes no expansion
assumption. -/
def expanderCode : LinearCode (ZMod 2) ↥L :=
  LinearCode.ofParityCheck (expanderParityCheck G L R)

/-- Membership in the binary expander code is the even-parity condition at every right vertex. -/
theorem mem_expanderCode_iff (x : ↥L → ZMod 2) : x ∈ expanderCode G L R ↔
    ∀ v : ↥R, (∑ u : ↥L, if G.Adj (u : V) (v : V) then x u else 0) = 0 := by
  rw [expanderCode, LinearCode.mem_ofParityCheck]
  constructor
  · intro h v
    have he : (LinearCode.syndrome (expanderParityCheck G L R) x) v = 0 := congrFun h v
    simpa [LinearCode.syndrome, Matrix.mulVec, dotProduct, expanderParityCheck, ite_mul] using he
  · intro h
    funext v
    simpa [LinearCode.syndrome, Matrix.mulVec, dotProduct, expanderParityCheck, ite_mul] using h v

private theorem binary_eq_one_of_ne_zero {z : ZMod 2} : z ≠ 0 → z = 1 := by
  have h : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide +kernel
  exact h z

/-- A nonzero codeword has weight above any real cutoff for which every nonempty set of left
vertices of at most that size has a unique right neighbor. -/
theorem lt_hammingNorm_of_uniqueNeighbor {x : ↥L → ZMod 2}
    (hx : x ∈ expanderCode G L R) (hx0 : x ≠ 0) {k : ℝ}
    (hunique : ∀ S ⊆ L, S.Nonempty → (S.card : ℝ) ≤ k →
      ∃ v ∈ R, (S.bipartiteBelow G.Adj v).card = 1) : k < (hammingNorm x : ℝ) := by
  let e : ↥L ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let supportOnLeft : Finset ↥L := univ.filter (fun u => x u ≠ 0)
  let S := supportOnLeft.map e
  have hsub : S ⊆ L := by
    intro v hv
    obtain ⟨u, _, e0⟩ := mem_map.mp hv
    exact e0 ▸ u.property
  have hmem (u : ↥L) : (u : V) ∈ S ↔ x u ≠ 0 := by
    constructor
    · intro h
      obtain ⟨v, hv, e0⟩ := mem_map.mp h
      have he : v = u := Subtype.ext e0
      subst v
      exact (mem_filter.mp hv).2
    · intro h
      exact mem_map.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have hne : S.Nonempty := by
    obtain ⟨u, hu⟩ : ∃ u : ↥L, x u ≠ 0 := by
      by_contra! h
      exact hx0 (funext h)
    exact ⟨u, (hmem u).mpr hu⟩
  have hcard : S.card = hammingNorm x := card_map e
  by_contra! hsmall
  obtain ⟨v, hv, hcardv⟩ := hunique S hsub hne (hcard ▸ hsmall)
  obtain ⟨given, hs⟩ := card_eq_one.mp hcardv
  have onlyNeighbor : ∀ y : V, y ∈ S.bipartiteBelow G.Adj v ↔ y = given := by
    intro y
    rw [hs, mem_singleton]
  have hg : given ∈ S ∧ G.Adj given v := by
    exact mem_filter.mp ((onlyNeighbor given).mpr rfl)
  let u : ↥L := ⟨given, hsub hg.1⟩
  have hxu : x u = 1 := binary_eq_one_of_ne_zero ((hmem u).mp hg.1)
  have hvanish (i : ↥L) (_hi : i ∈ (univ : Finset ↥L)) (hne : i ≠ u) :
      (if G.Adj (i : V) v then x i else 0) = 0 := by
    by_cases ha : G.Adj (i : V) v
    · rw [ite_eq_left ha]
      by_contra hxi
      have hsi : (i : V) ∈ S.bipartiteBelow G.Adj v :=
        mem_filter.mpr ⟨(hmem i).mpr hxi, ha⟩
      exact hne (Subtype.ext ((onlyNeighbor _).mp hsi))
    · exact ite_eq_right ha
  have hcheck := (mem_expanderCode_iff G L R x).mp hx ⟨v, hv⟩
  rw [sum_eq_single u hvanish (fun h => (h (mem_univ _)).elim), ite_eq_left hg.2, hxu] at hcheck
  exact one_ne_zero hcheck

/-- **Distance via unique neighbors.** If every nonempty left set of size at most $k$ has a
unique right neighbor, then the minimum distance of the binary parity code exceeds $k$.
The cutoff is rounded down on the integer distance scale; the zero code has infinite distance. -/
theorem expanderCode_minDist_gt_of_uniqueNeighbor {k : ℝ} (hk : 0 ≤ k)
    (hunique : ∀ S ⊆ L, S.Nonempty → (S.card : ℝ) ≤ k →
      ∃ v ∈ R, (S.bipartiteBelow G.Adj v).card = 1) :
    (⌊k⌋₊ : ℕ∞) < (expanderCode G L R).minDist := by
  have hle : ((⌊k⌋₊ + 1 : ℕ) : ℕ∞) ≤ (expanderCode G L R).minDist := by
    rw [LinearCode.minDist_eq_minWeight, LinearCode.le_minWeight_iff]
    intro c hc hne
    have h := lt_hammingNorm_of_uniqueNeighbor G L R hc hne hunique
    exact_mod_cast Nat.succ_le_of_lt ((Nat.floor_lt hk).mpr h)
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self ⌊k⌋₊) hle

/-- **Expander-code distance.** A left-regular bipartite graph of degree $D$ has a unique right
neighbor for every nonempty left set $S$ with more than $(D/2)|S|$ right neighbors. If this holds
up to size $\alpha |L|$, the parity-check code has minimum distance greater than $\alpha |L|$. -/
theorem expanderCode_minDist_gt_of_expansion [Fintype V]
    (hb : G.IsBipartiteWith (L : Set V) (R : Set V)) (D : ℕ)
    (hdeg : ∀ v ∈ L, G.degree v = D) {α : ℝ} (hα : 0 ≤ α)
    (hExpand : ∀ S ⊆ L, S.Nonempty → (S.card : ℝ) ≤ α * L.card →
      (D : ℝ) / 2 * S.card < (R.filter (fun v => 0 < (S.bipartiteBelow G.Adj v).card)).card) :
    (⌊α * L.card⌋₊ : ℕ∞) < (expanderCode G L R).minDist := by
  apply expanderCode_minDist_gt_of_uniqueNeighbor G L R (mul_nonneg hα (Nat.cast_nonneg _))
  intro S hSL hSn hsize
  have hcount := ((G.unique_neighbor_expansion hb D).1 (fun v hv => (hdeg v hv).le) S hSL).1
  let N := R.filter (fun v => 0 < (S.bipartiteBelow G.Adj v).card)
  let U := R.filter (fun v => (S.bipartiteBelow G.Adj v).card = 1)
  have hcards : 2 * N.card ≤ U.card + D * S.card := hcount
  have hreal : 2 * (N.card : ℝ) ≤ (U.card : ℝ) + (D : ℝ) * S.card := by exact_mod_cast hcards
  have hlarge : (D : ℝ) / 2 * S.card < (N.card : ℝ) := hExpand S hSL hSn hsize
  have hpos : (0 : ℝ) < U.card := by linarith only [hreal, hlarge]
  have hnat : 0 < U.card := by exact_mod_cast hpos
  obtain ⟨v, hv⟩ := card_pos.mp hnat
  exact ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩

end Cslib.CodingTheory

end
