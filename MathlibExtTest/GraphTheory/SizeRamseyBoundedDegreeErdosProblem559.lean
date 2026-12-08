/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.SizeRamseyBoundedDegreeErdosProblem559

/-!
# Tests for the resolution of Erdős Problem 559

Tests of `IsRamseyFor` and `sizeRamsey` on the single edge `⊤ : SimpleGraph (Fin 2)`: it is Ramsey
for itself (both colours of its edge occur), an edgeless host on `Fin 3` is not Ramsey for it, and
its size Ramsey number is `1`. Then corollaries of `sizeRamseyLinearBoundedDegree_refuted`: the
unfolded existential form, and the consequence that the witnesses are nonempty graphs, so
`R̂(G) / n` is unbounded.
-/

namespace MathlibExtTest.GraphTheory.SizeRamseyBoundedDegreeErdosProblem559

open MathlibExt.GraphTheory.SizeRamseyBoundedDegreeErdosProblem559Wanted

/-- The single edge is Ramsey for itself: whether its edge is red (`R`) or blue (`⊤ \ R`), the
graph of that colour is the whole edge. -/
private lemma isRamseyFor_top_fin_two :
    IsRamseyFor (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) := by
  intro R _
  have hFin2 : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    intro a b hab
    rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with ha | ha <;>
      rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with hb | hb <;> simp_all
  by_cases h : R.Adj 0 1
  · refine Or.inl (SimpleGraph.IsContained.of_le fun a b hab => ?_)
    rcases hFin2 a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm
  · refine Or.inr (SimpleGraph.IsContained.of_le fun a b hab => ?_)
    rw [SimpleGraph.sdiff_adj]
    rcases hFin2 a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hab, h⟩
    · exact ⟨hab, fun h' => h h'.symm⟩

/-- A graph that is Ramsey for the single edge has an edge: colour every edge blue. -/
private lemma edgeSet_nonempty_of_isRamseyFor {N : ℕ} {H : SimpleGraph (Fin N)}
    (hH : IsRamseyFor H (⊤ : SimpleGraph (Fin 2))) : H.edgeSet.Nonempty := by
  have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
  rcases hH ⊥ bot_le with h | h
  · obtain ⟨φ⟩ := h
    exact (φ.toHom.map_adj h01).elim
  · obtain ⟨φ⟩ := h
    exact ⟨_, (SimpleGraph.mem_edgeSet _).2 ((SimpleGraph.sdiff_adj _ _ _ _).1
      (φ.toHom.map_adj h01)).1⟩

/-- An edgeless host on `Fin 3` is not Ramsey for the single edge, although it has enough
vertices. -/
example : ¬ IsRamseyFor (⊥ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2)) := fun h => by
  simpa using edgeSet_nonempty_of_isRamseyFor h

/-- The size Ramsey number of the single edge is `1`. -/
example : sizeRamsey (⊤ : SimpleGraph (Fin 2)) = 1 := by
  have h1 : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    simp
  refine le_antisymm (Nat.sInf_le ⟨2, ⊤, h1, isRamseyFor_top_fin_two⟩)
    (le_csInf ⟨_, 2, ⊤, h1, isRamseyFor_top_fin_two⟩ ?_)
  rintro _ ⟨N, H, rfl, hH⟩
  rw [Nat.one_le_iff_ne_zero, Ne, Set.ncard_eq_zero (Set.toFinite _)]
  exact (edgeSet_nonempty_of_isRamseyFor hH).ne_empty

open Classical in
/-- The unfolded refutation: for some degree bound `d` and every real `C` there is a graph on
`Fin n` of maximum degree at most `d` with size Ramsey number more than `C n`. -/
example : ∃ d : ℕ, ∀ C : ℝ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.maxDegree ≤ d ∧ C * n < sizeRamsey G := by
  simpa only [sizeRamseyLinearBoundedDegree, not_forall, not_exists, not_le, exists_prop] using
    sizeRamseyLinearBoundedDegree_refuted

open Classical in
/-- The witnesses of the refutation are nonempty graphs (a graph on `Fin 0` has size Ramsey number
`0`, which never exceeds `C * 0`), so the ratio `R̂(G) / n` is unbounded on graphs of maximum
degree at most `d`. -/
example : ∃ d : ℕ, ∀ C : ℝ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    0 < n ∧ G.maxDegree ≤ d ∧ C < sizeRamsey G / n := by
  have h := sizeRamseyLinearBoundedDegree_refuted
  simp only [sizeRamseyLinearBoundedDegree, not_forall, not_exists, not_le] at h
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun C => ?_⟩
  obtain ⟨n, G, hG, hlt⟩ := hd C
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : sizeRamsey G = 0 := Nat.sInf_eq_zero.2 (Or.inl ⟨0, ⊥, by simp, fun _ _ =>
      Or.inl ⟨⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩⟩⟩)
    simp [h0] at hlt
  · refine ⟨n, G, hn, hG, ?_⟩
    rw [lt_div_iff₀ (by exact_mod_cast hn)]
    exact hlt

end MathlibExtTest.GraphTheory.SizeRamseyBoundedDegreeErdosProblem559
