/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.EffectiveResistanceModulus

/-!
# Tests for effective resistance and modulus on a simple graph

Witnesses for the definitions of `MathlibExt.Combinatorics.SimpleGraph.EffectiveResistanceModulus`
on the graph with two vertices joined by one edge, where the effective resistance, the effective
conductance and the modulus between the two vertices are all `1`:

* `![1, 0]` is a potential sending a unit current from `0` to `1`, so `R_eff(0, 1) = 1` and
  `C_eff(0, 1) = 1`;
* every density with every path of length at least `1` has energy at least `1`, and the density
  `1` attains it, so `Mod(0, 1) = 1`;

and on the graph with one vertex, where `R_eff(0, 0) = 0` and `Mod(0, 0) = 0`.
-/

open Matrix

namespace MathlibExtTest.GraphTheory.EffectiveResistanceModulus

open SimpleGraph

/-- The graph with two vertices joined by an edge. -/
abbrev K2 : SimpleGraph (Fin 2) := ⊤

theorem edgeFinset_K2 : K2.edgeFinset = {s(0, 1)} := by decide

theorem lapMatrix_mulVec_K2 :
    K2.lapMatrix ℝ *ᵥ ![1, 0] = Pi.single 0 1 - Pi.single 1 1 := by
  ext i
  fin_cases i <;>
    simp [lapMatrix, degMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem effectiveResistance_K2 : K2.effectiveResistance 0 1 = 1 := by
  have h := EndpointMapMultigraph.effectiveResistance_eq_sub_of_laplacian_mulVec
    (fun d : K2.Dart => d.fst) (fun d => d.snd) (w := fun _ => (1 / 2 : ℝ))
    (fun _ => by norm_num) (s := 0) (t := 1) (by decide) (v := ![1, 0])
    (by rw [EndpointMapMultigraph.laplacian_dart_eq_lapMatrix]; exact lapMatrix_mulVec_K2)
  unfold SimpleGraph.effectiveResistance
  rw [h.1]
  simp

example : K2.effectiveConductance 0 1 = 1 := by
  have h : (K2.effectiveConductance 0 1)⁻¹ = 1 := effectiveResistance_K2
  exact inv_eq_one.1 h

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

example : K1.effectiveResistance 0 0 = 0 := K1.effectiveResistance_self 0

example : K1.effectiveConductance 0 0 = 0 := K1.effectiveConductance_self 0

example : K1.modulus 0 0 = 0 := K1.modulus_self 0

example : K2.effectiveResistance 1 0 = 1 := by
  rw [K2.effectiveResistance_comm, effectiveResistance_K2]

end MathlibExtTest.GraphTheory.EffectiveResistanceModulus
