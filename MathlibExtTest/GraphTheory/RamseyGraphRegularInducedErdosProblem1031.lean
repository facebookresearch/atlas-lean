/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RamseyGraphRegularInducedErdosProblem1031

namespace MathlibExtTest.GraphTheory.RamseyGraphRegularInducedErdosProblem1031

open MathlibExt.GraphTheory.RamseyGraphRegularInducedErdosProblem1031Wanted

/-- Corollary: for every fixed `k`, all large enough graphs with no clique and no independent set
of size `10 log n` have a regular induced subgraph on at least `k` vertices that is neither complete
nor empty. -/
example (k : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    (∀ s : Finset (Fin n), (G.IsClique (s : Set (Fin n)) ∨ G.IsIndepSet (s : Set (Fin n))) →
      (s.card : ℝ) < 10 * Real.log n) →
    ∃ s : Finset (Fin n), k ≤ s.card ∧
      (∃ d : ℕ, ∀ v ∈ s, (G.neighborSet v ∩ (s : Set (Fin n))).ncard = d) ∧
      ¬ G.IsClique (s : Set (Fin n)) ∧ ¬ G.IsIndepSet (s : Set (Fin n)) := by
  obtain ⟨c, hc, h⟩ := ramseyGraphLargeRegularInduced_holds
  have hlog : Filter.Tendsto (fun n : ℕ => c * Real.log n) Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  filter_upwards [h, hlog.eventually_ge_atTop (k : ℝ)] with n hn hk G hG
  obtain ⟨s, hs, hreg, hnc, hni⟩ := hn G hG
  exact ⟨s, by exact_mod_cast hk.trans hs, hreg, hnc, hni⟩

/-- Corollary: for all large `n`, every graph on `n` vertices has a clique or an independent set
on at least `10 log n` vertices, or a regular induced subgraph that is neither complete nor empty
(so on at least `4` vertices). -/
example : ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    (∃ s : Finset (Fin n), (G.IsClique (s : Set (Fin n)) ∨ G.IsIndepSet (s : Set (Fin n))) ∧
      10 * Real.log n ≤ s.card) ∨
    ∃ s : Finset (Fin n), (∃ d : ℕ, ∀ v ∈ s, (G.neighborSet v ∩ (s : Set (Fin n))).ncard = d) ∧
      ¬ G.IsClique (s : Set (Fin n)) ∧ ¬ G.IsIndepSet (s : Set (Fin n)) := by
  obtain ⟨c, -, h⟩ := ramseyGraphLargeRegularInduced_holds
  filter_upwards [h] with n hn G
  by_cases hG : ∀ s : Finset (Fin n),
      (G.IsClique (s : Set (Fin n)) ∨ G.IsIndepSet (s : Set (Fin n))) →
        (s.card : ℝ) < 10 * Real.log n
  · obtain ⟨s, -, hreg, hnc, hni⟩ := hn G hG
    exact Or.inr ⟨s, hreg, hnc, hni⟩
  · push Not at hG
    obtain ⟨s, hs, hle⟩ := hG
    exact Or.inl ⟨s, hs, hle⟩

/-! The conclusion's three conditions on the graph `2K₂` on `Fin 4` (edges `01` and `23`). -/

/-- Two disjoint edges: `0 - 1` and `2 - 3`. -/
private def twoEdges : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ a.val / 2 = b.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel twoEdges.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ a.val / 2 = b.val / 2))

private lemma ncard_neighborSet_inter (v : Fin 4) (s : Finset (Fin 4)) :
    (twoEdges.neighborSet v ∩ (s : Set (Fin 4))).ncard = (s.filter (twoEdges.Adj v)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [and_comm]

/-- All four vertices: `1`-regular, neither complete nor empty. -/
example : (∃ d : ℕ, ∀ v ∈ (Finset.univ : Finset (Fin 4)),
      (twoEdges.neighborSet v ∩ ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))).ncard = d) ∧
    ¬ twoEdges.IsClique ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) ∧
    ¬ twoEdges.IsIndepSet ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) := by
  refine ⟨⟨1, fun v _ => by rw [ncard_neighborSet_inter]; revert v; decide⟩, ?_, ?_⟩
  · intro h
    exact (by decide : ¬ twoEdges.Adj 0 2) (h (by simp) (by simp) (by decide))
  · intro h
    exact h (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 1) (by decide)

/-- `{0, 1, 2}` is not regular: `0` has a neighbour in it, `2` has none. -/
example : ¬ ∃ d : ℕ, ∀ v ∈ ({0, 1, 2} : Finset (Fin 4)),
    (twoEdges.neighborSet v ∩ (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))).ncard = d := by
  rintro ⟨d, hd⟩
  have h0 := hd 0 (by simp)
  have h2 := hd 2 (by simp)
  rw [ncard_neighborSet_inter] at h0 h2
  have e0 : (({0, 1, 2} : Finset (Fin 4)).filter (twoEdges.Adj 0)).card = 1 := by decide
  have e2 : (({0, 1, 2} : Finset (Fin 4)).filter (twoEdges.Adj 2)).card = 0 := by decide
  omega

/-- `{0, 1}` is regular (`1`-regular) but complete. -/
example : (∃ d : ℕ, ∀ v ∈ ({0, 1} : Finset (Fin 4)),
      (twoEdges.neighborSet v ∩ (({0, 1} : Finset (Fin 4)) : Set (Fin 4))).ncard = d) ∧
    twoEdges.IsClique (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
  refine ⟨⟨1, fun v hv => by rw [ncard_neighborSet_inter]; revert v; decide⟩, ?_⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact absurd rfl hab | decide

/-- `{0, 2}` is regular (`0`-regular) but empty. -/
example : (∃ d : ℕ, ∀ v ∈ ({0, 2} : Finset (Fin 4)),
      (twoEdges.neighborSet v ∩ (({0, 2} : Finset (Fin 4)) : Set (Fin 4))).ncard = d) ∧
    twoEdges.IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
  refine ⟨⟨0, fun v hv => by rw [ncard_neighborSet_inter]; revert v; decide⟩, ?_⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact absurd rfl hab | decide

end MathlibExtTest.GraphTheory.RamseyGraphRegularInducedErdosProblem1031
