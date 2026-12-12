/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.EffectiveResistanceModulus

/-!
# Tests for effective resistance, capacity and modulus on a simple graph

Witnesses for the definitions of `MathlibExt.Combinatorics.SimpleGraph.EffectiveResistanceModulus`
on the graph with two vertices joined by one edge, where the effective resistance, the capacity
and the modulus between the two vertices are all `1`:

* `![1, 0]` is a potential sending a unit current from `0` to `1`, so `R_eff(0, 1) = 1`;
* the edge energy of a function with `U 0 = 0` and `U 1 = 1` is `1`, so `cap(0, 1) = 1`;
* every density with every path of length at least `1` has energy at least `1`, and the density
  `1` attains it, so `Mod(0, 1) = 1`;
* for a single vertex there is no admissible function and no admissible density, so the capacity
  and the modulus are `0`, as is the effective resistance.
-/

open Matrix

namespace MathlibExtTest.GraphTheory.EffectiveResistanceModulus

open SimpleGraph

/-- The graph with two vertices joined by an edge. -/
abbrev K2 : SimpleGraph (Fin 2) := ⊤

theorem edgeFinset_K2 : K2.edgeFinset = {s(0, 1)} := by decide

example : K2.IsUnitCurrentPotential 0 1 ![1, 0] := by
  unfold IsUnitCurrentPotential
  ext i
  fin_cases i <;>
    simp [lapMatrix, degMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

example : K2.effectiveResistance 0 1 = 1 := by
  have hu : K2.IsUnitCurrentPotential 0 1 ![1, 0] := by
    unfold IsUnitCurrentPotential
    ext i
    fin_cases i <;>
      simp [lapMatrix, degMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [effectiveResistance_eq_of_potential K2 (by simp [connected_top]) hu]
  simp

example : K2.capacity 0 1 = 1 := by
  have h : K2.edgeEnergy '' {U : Fin 2 → ℝ | U 0 = 0 ∧ U 1 = 1} = {1} := by
    ext x
    constructor
    · rintro ⟨U, ⟨h0, h1⟩, rfl⟩
      rw [edgeEnergy, edgeFinset_K2, Finset.sum_singleton]
      simp [h0, h1]
    · rintro rfl
      refine ⟨![0, 1], ⟨by simp, by simp⟩, ?_⟩
      rw [edgeEnergy, edgeFinset_K2, Finset.sum_singleton]
      simp
  rw [capacity, h, csInf_singleton]

/-- The path with the single edge `0 1`. -/
def edgePath : K2.Path 0 1 :=
  ⟨SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil, by simp⟩

example : K2.modulus 0 1 = 1 := by
  have hone : (fun _ : Sym2 (Fin 2) => (1 : ℝ)) ∈
      {ρ : Sym2 (Fin 2) → ℝ | (∀ e ∈ K2.edgeSet, 0 ≤ ρ e) ∧
        ∀ p : K2.Path 0 1, 1 ≤ (p.1.edges.map ρ).sum} := by
    refine ⟨fun _ _ => zero_le_one, fun p => ?_⟩
    have hlen : 0 < p.1.length := by
      rcases Nat.eq_zero_or_pos p.1.length with h | h
      · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h) (by decide)
      · exact h
    simp only [List.map_const', List.sum_replicate, SimpleGraph.Walk.length_edges, nsmul_eq_mul,
      mul_one]
    exact_mod_cast hlen
  unfold modulus
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨_, hone, ?_⟩
    · rintro _ ⟨ρ, -, rfl⟩
      exact Finset.sum_nonneg fun e _ => sq_nonneg _
    · simp only [edgeFinset_K2, Finset.sum_singleton]
      simp
  · refine le_csInf ⟨_, _, hone, rfl⟩ ?_
    rintro _ ⟨ρ, ⟨-, hadm⟩, rfl⟩
    have h1 := hadm edgePath
    simp only [edgePath, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    simp only [edgeFinset_K2, Finset.sum_singleton]
    nlinarith

/-- The graph with one vertex. -/
abbrev K1 : SimpleGraph (Fin 1) := ⊥

example : K1.effectiveResistance 0 0 = 0 := by
  have hu : K1.IsUnitCurrentPotential 0 0 0 := by
    unfold IsUnitCurrentPotential
    simp
  have hc : K1.Connected :=
    (connected_iff K1).2 ⟨fun u v => by rw [Subsingleton.elim u v], inferInstance⟩
  rw [effectiveResistance_eq_of_potential K1 hc hu]
  simp

example : K1.capacity 0 0 = 0 := by
  have h : {U : Fin 1 → ℝ | U 0 = 0 ∧ U 0 = 1} = ∅ := by
    ext U
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨h0, h1⟩
    exact zero_ne_one (h0.symm.trans h1)
  rw [capacity, h, Set.image_empty, Real.sInf_empty]

end MathlibExtTest.GraphTheory.EffectiveResistanceModulus
