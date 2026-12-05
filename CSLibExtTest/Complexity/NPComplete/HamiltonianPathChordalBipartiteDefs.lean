/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianPathChordalBipartiteDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathChordalBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance Graph HamiltonianPathUndirectedFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianPathUndirectedInstance) :
    hamiltonianPathChordalBipartiteDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  simp [hamiltonianPathChordalBipartiteDec, bitDecode_bitEncode]

private theorem adj_iff (i : HamiltonianPathUndirectedInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

private instance (i : HamiltonianPathUndirectedInstance) : DecidableRel (Graph i).Adj :=
  fun u v => decidable_of_iff _ (adj_iff i u v).symm

/-- The path `0 - 1 - 2`. -/
private abbrev p3 : HamiltonianPathUndirectedInstance :=
  (3, [(0, 1), (1, 2)])

/-- The star with center `0` and leaves `1`, `2`, `3`. -/
private abbrev star : HamiltonianPathUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3)])

/-- The triangle on `0, 1, 2`. -/
private abbrev k3 : HamiltonianPathUndirectedInstance :=
  (3, [(0, 1), (1, 2), (0, 2)])

/-- The 6-cycle `0 - 1 - 2 - 3 - 4 - 5 - 0`. -/
private abbrev c6 : HamiltonianPathUndirectedInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)])

private theorem p3_base : HamiltonianPathUndirected.WellFormed p3 := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

private theorem star_base : HamiltonianPathUndirected.WellFormed star := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

private theorem k3_base : HamiltonianPathUndirected.WellFormed k3 := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

private theorem c6_base : HamiltonianPathUndirected.WellFormed c6 := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

/-- The path `0, 1, 2` is a Hamiltonian path of `p3`. -/
private theorem p3_feasible : HamiltonianPathUndirectedFeasible p3 := by
  refine ⟨[0, 1, 2], by decide, rfl, by decide, ?_⟩
  intro j h
  have hj : j < 2 := by simp at h; omega
  interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide

/-- The path `0, 1, 2` is a Hamiltonian path of the triangle. -/
private theorem k3_feasible : HamiltonianPathUndirectedFeasible k3 := by
  refine ⟨[0, 1, 2], by decide, rfl, by decide, ?_⟩
  intro j h
  have hj : j < 2 := by simp at h; omega
  interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide

/-- The path `0, 1, 2, 3, 4, 5` is a Hamiltonian path of the 6-cycle. -/
private theorem c6_feasible : HamiltonianPathUndirectedFeasible c6 := by
  refine ⟨[0, 1, 2, 3, 4, 5], by decide, rfl, by decide, ?_⟩
  intro j h
  have hj : j < 5 := by simp at h; omega
  interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide

/-- The side of a vertex in a 2-coloring. -/
private def p3_bipartiteSide (u : ℕ) : Bool :=
  decide (u ∈ [1])

private theorem p3_bipartite : (Graph p3).IsBipartite := by
  have h : ∀ u v : Fin p3.1, (Graph p3).Adj u v →
      p3_bipartiteSide u ≠ p3_bipartiteSide v := by
    decide +kernel
  exact ⟨SimpleGraph.Coloring.mk (fun v => if p3_bipartiteSide v then 1 else 0)
    fun {u v} huv => by
      have := h u v huv
      cases hu : p3_bipartiteSide u <;> cases hv : p3_bipartiteSide v <;> simp_all⟩

/-- The side of a vertex in a 2-coloring. -/
private def star_bipartiteSide (u : ℕ) : Bool :=
  decide (u ∈ [1, 2, 3])

private theorem star_bipartite : (Graph star).IsBipartite := by
  have h : ∀ u v : Fin star.1, (Graph star).Adj u v →
      star_bipartiteSide u ≠ star_bipartiteSide v := by
    decide +kernel
  exact ⟨SimpleGraph.Coloring.mk (fun v => if star_bipartiteSide v then 1 else 0)
    fun {u v} huv => by
      have := h u v huv
      cases hu : star_bipartiteSide u <;> cases hv : star_bipartiteSide v <;> simp_all⟩

/-- The side of a vertex in a 2-coloring. -/
private def c6_bipartiteSide (u : ℕ) : Bool :=
  decide (u ∈ [1, 3, 5])

private theorem c6_bipartite : (Graph c6).IsBipartite := by
  have h : ∀ u v : Fin c6.1, (Graph c6).Adj u v →
      c6_bipartiteSide u ≠ c6_bipartiteSide v := by
    decide +kernel
  exact ⟨SimpleGraph.Coloring.mk (fun v => if c6_bipartiteSide v then 1 else 0)
    fun {u v} huv => by
      have := h u v huv
      cases hu : c6_bipartiteSide u <;> cases hv : c6_bipartiteSide v <;> simp_all⟩

/-- No induced cycle of length at least `6` fits on 3 vertices. -/
private theorem p3_noCycle :
    ∀ k, 6 ≤ k → ¬ (SimpleGraph.cycleGraph k).IsIndContained (Graph p3) := by
  rintro k hk ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- No induced cycle of length at least `6` fits on 4 vertices. -/
private theorem star_noCycle :
    ∀ k, 6 ≤ k → ¬ (SimpleGraph.cycleGraph k).IsIndContained (Graph star) := by
  rintro k hk ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- Every ordering of the four vertices of the star puts two leaves next to each other. -/
private theorem star_infeasible : ¬ HamiltonianPathUndirectedFeasible star := by
  rintro ⟨path, hnd, hlen, -, hadj⟩
  match path, hlen with
  | [a, b, c, d], _ =>
    have h0 := hadj 0 (by simp)
    have h1 := hadj 1 (by simp)
    have h2 := hadj 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
    clear hadj
    revert a b c d
    decide

private theorem c6_graph : Graph c6 = SimpleGraph.cycleGraph 6 := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.cycleGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The decision problem accepts the path `0 - 1 - 2`. -/
example : hamiltonianPathChordalBipartiteDec (bitEncode p3) = true := by
  have hw : WellFormed p3 := ⟨p3_base, p3_bipartite, p3_noCycle⟩
  simp [hamiltonianPathChordalBipartiteDec, bitDecode_bitEncode, hw, p3_feasible]

/-- The star is a well-formed chordal bipartite instance without a Hamiltonian path: rejected. -/
example : hamiltonianPathChordalBipartiteDec (bitEncode star) = false := by
  have hw : WellFormed star := ⟨star_base, star_bipartite, star_noCycle⟩
  simp [hamiltonianPathChordalBipartiteDec, bitDecode_bitEncode, hw, star_infeasible]

/-- The triangle has a Hamiltonian path and no long induced cycle, but it is not bipartite: the
problem rejects it. -/
example : HamiltonianPathUndirected.WellFormed k3 ∧ HamiltonianPathUndirectedFeasible k3 ∧
    hamiltonianPathChordalBipartiteDec (bitEncode k3) = false := by
  have hb : ¬ (Graph k3).IsBipartite := by
    rintro ⟨col⟩
    have h01 : col 0 ≠ col 1 := col.valid (by decide)
    have h12 : col 1 ≠ col 2 := col.valid (by decide)
    have h02 : col 0 ≠ col 2 := col.valid (by decide)
    revert h01 h12 h02
    generalize col 0 = x; generalize col 1 = y; generalize col 2 = z
    revert x y z
    decide
  have hw : ¬ WellFormed k3 := fun h => hb h.2.1
  exact ⟨k3_base, k3_feasible,
    by simp [hamiltonianPathChordalBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- The 6-cycle is bipartite and has a Hamiltonian path, but it is itself an induced cycle of
length `6`, so it is not chordal bipartite: the problem rejects it. -/
example : HamiltonianPathUndirected.WellFormed c6 ∧ (Graph c6).IsBipartite ∧
    HamiltonianPathUndirectedFeasible c6 ∧
    hamiltonianPathChordalBipartiteDec (bitEncode c6) = false := by
  have hw : ¬ WellFormed c6 := fun h => h.2.2 6 le_rfl (by rw [c6_graph])
  exact ⟨c6_base, c6_bipartite, c6_feasible,
    by simp [hamiltonianPathChordalBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianPathChordalBipartiteDec [true] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [hamiltonianPathChordalBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathChordalBipartite
