/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A size bound for dominating defensive alliances

Let `S` be a dominating set of a finite simple graph on `n` vertices such that every `v ∈ S` has
at least `k` more neighbours inside `S` than outside (a global defensive `k`-alliance). Then
`k * #S + n ≤ #S ^ 2`.

Count the edges between `S` and its complement: each outside vertex has a neighbour in `S`, and
each `v ∈ S` has at most `(#S - 1 - k) / 2`-many outside neighbours.

## Main results

* `SimpleGraph.card_sq_ge_mul_card_add_card_of_dominating_alliance`
-/

@[expose] public section

namespace SimpleGraph

/-- If every vertex outside `S` has a neighbour in `S` and every `v ∈ S` has at least `k` more
neighbours in `S` than outside `S`, then `#S ^ 2 ≥ k * #S + Fintype.card V`. -/
theorem card_sq_ge_mul_card_add_card_of_dominating_alliance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (k : ℤ)
    (hdom : ∀ v : V, v ∉ S → ∃ u ∈ S, G.Adj v u)
    (halliance : ∀ v ∈ S,
      (↑((S.filter (G.Adj v)).card) : ℤ) ≥
      ↑(((Finset.univ \ S).filter (G.Adj v)).card) + k) :
    (↑S.card : ℤ) ^ 2 ≥ k * ↑S.card + ↑(Fintype.card V) := by
  have hsum_total : (∑ v ∈ S, ((↑((S.filter (G.Adj v)).card) : ℤ) -
      ↑(((Finset.univ \ S).filter (G.Adj v)).card))) ≥ k * ↑S.card := by
    have h1 : ∀ v ∈ S, (↑((S.filter (G.Adj v)).card) : ℤ) -
        ↑(((Finset.univ \ S).filter (G.Adj v)).card) ≥ k := by
      intro v hv; linarith [halliance v hv]
    calc (∑ v ∈ S, ((↑((S.filter (G.Adj v)).card) : ℤ) -
        ↑(((Finset.univ \ S).filter (G.Adj v)).card)))
        ≥ ∑ _v ∈ S, k := Finset.sum_le_sum h1
      _ = k * ↑S.card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hloopless : ∀ v : V, ¬ G.Adj v v := fun v h => (G.ne_of_adj h).irrefl
  have hub_inner : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ S.card - 1 := by
    intro v hv
    have hsub : S.filter (G.Adj v) ⊆ S.erase v := by
      intro u hu
      simp only [Finset.mem_filter] at hu
      rw [Finset.mem_erase]
      refine ⟨?_, hu.1⟩
      intro heq
      rw [heq] at hu
      exact hloopless v hu.2
    calc (S.filter (G.Adj v)).card ≤ (S.erase v).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hv
  have hub : (∑ v ∈ S, (↑((S.filter (G.Adj v)).card) : ℤ)) ≤
      ↑S.card * (↑S.card - 1) := by
    calc (∑ v ∈ S, (↑((S.filter (G.Adj v)).card) : ℤ))
        ≤ ∑ _v ∈ S, (↑S.card - 1 : ℤ) := by
          apply Finset.sum_le_sum
          intro v hv
          have h := hub_inner v hv
          have hpos : S.card ≥ 1 := Finset.card_pos.mpr ⟨v, hv⟩
          omega
      _ = ↑S.card * (↑S.card - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hswap : (∑ v ∈ S, (↑(((Finset.univ \ S).filter (G.Adj v)).card) : ℤ)) =
      (∑ u ∈ (Finset.univ \ S), (↑((S.filter (G.Adj u)).card) : ℤ)) := by
    simp_rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_comm]
    congr 1; ext u; congr 1; ext v
    simp [G.adj_comm v u]
  have hlb_term : ∀ u ∈ (Finset.univ \ S), (S.filter (G.Adj u)).card ≥ 1 := by
    intro u hu
    have hu' : u ∉ S := (Finset.mem_sdiff.mp hu).2
    obtain ⟨w, hw, hadj⟩ := hdom u hu'
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hadj⟩⟩
  have hlb : (∑ u ∈ (Finset.univ \ S), (↑((S.filter (G.Adj u)).card) : ℤ)) ≥
      ↑(Finset.univ \ S).card := by
    calc (∑ u ∈ (Finset.univ \ S), (↑((S.filter (G.Adj u)).card) : ℤ))
        ≥ ∑ _u ∈ (Finset.univ \ S), (1 : ℤ) := by
          apply Finset.sum_le_sum
          intro u hu
          exact_mod_cast hlb_term u hu
      _ = ↑(Finset.univ \ S).card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_eq : ((Finset.univ \ S).card : ℤ) = ↑(Fintype.card V) - ↑S.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have h2 : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
    omega
  have hlb2 : (∑ v ∈ S, (↑(((Finset.univ \ S).filter (G.Adj v)).card) : ℤ)) ≥
      ↑(Fintype.card V) - ↑S.card := by
    rw [hswap]; linarith [hlb, hcard_eq]
  have combined : (∑ v ∈ S, ((↑((S.filter (G.Adj v)).card) : ℤ) -
      ↑(((Finset.univ \ S).filter (G.Adj v)).card))) =
      (∑ v ∈ S, (↑((S.filter (G.Adj v)).card) : ℤ)) -
      (∑ v ∈ S, (↑(((Finset.univ \ S).filter (G.Adj v)).card) : ℤ)) := by
    rw [Finset.sum_sub_distrib]
  nlinarith [hub, hlb2, hsum_total, combined]

end SimpleGraph
