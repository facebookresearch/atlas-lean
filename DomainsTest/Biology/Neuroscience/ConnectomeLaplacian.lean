/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.ConnectomeLaplacian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the normalized connectome Laplacian

Concrete paths, triangles, and disconnected mixtures exercise
`Connectome.normalizedLaplacian_spectrum`.
-/

namespace DomainsTest.Biology.Neuroscience.ConnectomeLaplacian

open Matrix WeightedGraphSignal Connectome

private def path : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]

private theorem path_symm : path.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem path_nonneg : ∀ u v, 0 ≤ path u v := by
  intro u v
  fin_cases u <;> fin_cases v <;> norm_num [path]

private theorem path_diag : ∀ i, path i i = 0 := by
  intro i
  fin_cases i <;> rfl

private theorem path_degree : ∀ v, 0 < degree path v := by
  intro v
  fin_cases v <;> norm_num [degree, path, Fin.sum_univ_succ]

private theorem path_connected : (posWeightGraph path).Connected := by
  have h01 : (posWeightGraph path).Adj 0 1 :=
    EndpointMapMultigraph.underlyingGraph_adj_of_ne
      (fun p : {p : Fin 3 × Fin 3 // 0 < path p.1 p.2} => p.val.1)
      (fun p => p.val.2) (e := ⟨(0, 1), by norm_num [path]⟩) (by decide)
  have h12 : (posWeightGraph path).Adj 1 2 :=
    EndpointMapMultigraph.underlyingGraph_adj_of_ne
      (fun p : {p : Fin 3 × Fin 3 // 0 < path p.1 p.2} => p.val.1)
      (fun p => p.val.2) (e := ⟨(1, 2), by norm_num [path]⟩) (by decide)
  have h (v : Fin 3) : (posWeightGraph path).Reachable 1 v := by
    fin_cases v
    · exact h01.symm.reachable
    · exact .refl _
    · exact h12.reachable
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (h u).symm.trans (h v), ⟨0⟩⟩

private theorem path_bipartite :
    IsBipartiteComponent path ((posWeightGraph path).connectedComponentMk 1) := by
  refine ⟨{0, 2}, {1}, ⟨0, by simp⟩, ⟨1, by simp⟩, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v
    fin_cases v <;> simp
  · intro v
    have h := SimpleGraph.ConnectedComponent.sound (path_connected.preconnected v 1)
    fin_cases v <;> simp_all
  · intro u v
    fin_cases u <;> fin_cases v <;> norm_num [path]

example : Module.finrank ℝ (normalized path).mulVecLin.ker = 1 := by
  have h := (normalizedLaplacian_spectrum path path_symm path_nonneg path_diag path_degree
    (by decide)).1
  rw [SimpleGraph.card_connectedComponent_eq_one_iff.mpr path_connected] at h
  exact h

example : 0 < (normalized_symmetric path path_symm).eigenvalues finrank_euclideanSpace ⟨1, by decide⟩ :=
  (normalizedLaplacian_spectrum path path_symm path_nonneg path_diag path_degree
    (by decide)).2.1.mpr path_connected

example (x : Fin 3 → ℝ) (hx : normalized path *ᵥ x = 0) :
    ∃ c : ℝ, x = c • (‖scaled path 1‖⁻¹ • ⇑(scaled path 1)) :=
  ((normalizedLaplacian_spectrum path path_symm path_nonneg path_diag path_degree
    (by decide)).2.2.1 path_connected x).mp hx

example : (normalized_symmetric path path_symm).eigenvalues finrank_euclideanSpace ⟨0, by decide⟩ = 2 :=
  (normalizedLaplacian_spectrum path path_symm path_nonneg path_diag path_degree
    (by decide)).2.2.2.mpr ⟨_, path_bipartite⟩

private def triangle : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 1; 1, 1, 0]

private theorem triangle_symm : triangle.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem triangle_nonneg : ∀ u v, 0 ≤ triangle u v := by
  intro u v
  fin_cases u <;> fin_cases v <;> norm_num [triangle]

private theorem triangle_diag : ∀ i, triangle i i = 0 := by
  intro i
  fin_cases i <;> rfl

private theorem triangle_degree : ∀ v, 0 < degree triangle v := by
  intro v
  fin_cases v <;> norm_num [degree, triangle, Fin.sum_univ_succ]

private theorem triangle_no_bipartite :
    ¬ ∃ c : (posWeightGraph triangle).ConnectedComponent, IsBipartiteComponent triangle c := by
  rintro ⟨c, A, B, ⟨u, hu⟩, _, hd, _, he⟩
  have hdis := Set.disjoint_left.mp hd
  have h01 := he 0 1 (by norm_num [triangle])
  have h12 := he 1 2 (by norm_num [triangle])
  have h20 := he 2 0 (by norm_num [triangle])
  fin_cases u
  · have h1 := h01.1 hu
    have h2 := h12.2 h1
    exact hdis hu (h20.1 h2)
  · have h2 := h12.1 hu
    have h0 := h20.2 h2
    exact hdis hu (h01.1 h0)
  · have h0 := h20.1 hu
    have h1 := h01.2 h0
    exact hdis hu (h12.1 h1)

example : (normalized_symmetric triangle triangle_symm).eigenvalues
    finrank_euclideanSpace ⟨0, by decide⟩ < 2 := by
  apply lt_of_le_of_ne (eigenvalues_mem_Icc triangle triangle_symm triangle_nonneg triangle_degree _).2
  intro he
  exact triangle_no_bipartite ((normalizedLaplacian_spectrum triangle triangle_symm
    triangle_nonneg triangle_diag triangle_degree (by decide)).2.2.2.mp he)

private def mixed : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 1, 1; 0, 0, 1, 0, 1; 0, 0, 1, 1, 0]

private theorem mixed_symm : mixed.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem mixed_nonneg : ∀ u v, 0 ≤ mixed u v := by
  intro u v
  fin_cases u <;> fin_cases v <;> norm_num [mixed]

private theorem mixed_diag : ∀ i, mixed i i = 0 := by
  intro i
  fin_cases i <;> rfl

private theorem mixed_degree : ∀ v, 0 < degree mixed v := by
  intro v
  fin_cases v <;> norm_num [degree, mixed, Fin.sum_univ_succ]

private theorem mixed_edge : (posWeightGraph mixed).Adj 0 1 :=
  EndpointMapMultigraph.underlyingGraph_adj_of_ne
    (fun p : {p : Fin 5 × Fin 5 // 0 < mixed p.1 p.2} => p.val.1)
    (fun p => p.val.2) (e := ⟨(0, 1), by norm_num [mixed]⟩) (by decide)

private theorem mixed_component : ∀ v : Fin 5,
    (posWeightGraph mixed).connectedComponentMk v = (posWeightGraph mixed).connectedComponentMk 0 ↔
      v = 0 ∨ v = 1 := by
  intro v
  constructor
  · intro hc
    have hr := SimpleGraph.ConnectedComponent.exact hc.symm
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have hpres : ∀ u w, (posWeightGraph mixed).Adj u w → (u = 0 ∨ u = 1 ↔ w = 0 ∨ w = 1) := by
      intro u w h
      obtain ⟨_, p, hp | hp⟩ := (EndpointMapMultigraph.underlyingGraph_adj _ _).mp h
      · rcases p with ⟨⟨a, b⟩, hab⟩
        obtain ⟨rfl, rfl⟩ := hp
        fin_cases a <;> fin_cases b <;> norm_num [mixed] at hab <;> norm_num
      · rcases p with ⟨⟨a, b⟩, hab⟩
        obtain ⟨rfl, rfl⟩ := hp
        fin_cases a <;> fin_cases b <;> norm_num [mixed] at hab <;> norm_num
    clear hc
    induction hr with
    | refl => exact Or.inl rfl
    | tail _ h ih => exact (hpres _ _ h).mp ih
  · rintro (rfl | rfl)
    · rfl
    · exact SimpleGraph.ConnectedComponent.sound mixed_edge.symm.reachable

private theorem mixed_disconnected : ¬ (posWeightGraph mixed).Connected := by
  intro h
  have hc := SimpleGraph.ConnectedComponent.sound (h.preconnected 2 0)
  have := (mixed_component 2).mp hc
  norm_num at this

private theorem mixed_component_count : Nat.card (posWeightGraph mixed).ConnectedComponent = 2 := by
  classical
  have h23 : (posWeightGraph mixed).Adj 2 3 :=
    EndpointMapMultigraph.underlyingGraph_adj_of_ne
      (fun p : {p : Fin 5 × Fin 5 // 0 < mixed p.1 p.2} => p.val.1)
      (fun p => p.val.2) (e := ⟨(2, 3), by norm_num [mixed]⟩) (by decide)
  have h24 : (posWeightGraph mixed).Adj 2 4 :=
    EndpointMapMultigraph.underlyingGraph_adj_of_ne
      (fun p : {p : Fin 5 × Fin 5 // 0 < mixed p.1 p.2} => p.val.1)
      (fun p => p.val.2) (e := ⟨(2, 4), by norm_num [mixed]⟩) (by decide)
  apply Nat.card_eq_two_iff.mpr
  refine ⟨(posWeightGraph mixed).connectedComponentMk 0,
    (posWeightGraph mixed).connectedComponentMk 2, ?_, ?_⟩
  · intro h
    have := (mixed_component 2).mp h.symm
    norm_num at this
  · apply Set.eq_univ_of_forall
    intro c
    change c = (posWeightGraph mixed).connectedComponentMk 0 ∨
      c = (posWeightGraph mixed).connectedComponentMk 2
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inl (SimpleGraph.ConnectedComponent.sound mixed_edge.symm.reachable)
      · exact Or.inr rfl
      · exact Or.inr (SimpleGraph.ConnectedComponent.sound h23.symm.reachable)
      · exact Or.inr (SimpleGraph.ConnectedComponent.sound h24.symm.reachable)

example : Module.finrank ℝ (normalized mixed).mulVecLin.ker = 2 := by
  rw [(normalizedLaplacian_spectrum mixed mixed_symm mixed_nonneg mixed_diag mixed_degree
    (by decide)).1, mixed_component_count]

private theorem mixed_bipartite :
    IsBipartiteComponent mixed ((posWeightGraph mixed).connectedComponentMk 0) := by
  refine ⟨{0}, {1}, ⟨0, by simp⟩, ⟨1, by simp⟩, ?_, ?_, ?_⟩
  · simp
  · intro v
    simpa using (mixed_component v).symm
  · intro u v
    fin_cases u <;> fin_cases v <;> norm_num [mixed]

example : (normalized_symmetric mixed mixed_symm).eigenvalues
    finrank_euclideanSpace ⟨3, by decide⟩ = 0 := by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    exact mixed_disconnected ((normalizedLaplacian_spectrum mixed mixed_symm mixed_nonneg
      mixed_diag mixed_degree (by decide)).2.1.mp h)
  · exact (eigenvalues_mem_Icc mixed mixed_symm mixed_nonneg mixed_degree _).1

private theorem mixed_triangle_not_bipartite :
    ¬ IsBipartiteComponent mixed ((posWeightGraph mixed).connectedComponentMk 2) := by
  rintro ⟨A, B, _, _, hd, hc, he⟩
  have hdis := Set.disjoint_left.mp hd
  have h23 := he 2 3 (by norm_num [mixed])
  have h34 := he 3 4 (by norm_num [mixed])
  have h42 := he 4 2 (by norm_num [mixed])
  rcases (hc 2).mpr rfl with h2 | h2
  · exact hdis h2 (h42.1 (h34.2 (h23.1 h2)))
  · exact hdis (h42.2 (h34.1 (h23.2 h2))) h2

example : (normalized_symmetric mixed mixed_symm).eigenvalues
    finrank_euclideanSpace ⟨0, by decide⟩ = 2 ∧
    ∃ c : (posWeightGraph mixed).ConnectedComponent, ¬ IsBipartiteComponent mixed c :=
  ⟨(normalizedLaplacian_spectrum mixed mixed_symm mixed_nonneg mixed_diag mixed_degree
    (by decide)).2.2.2.mpr ⟨_, mixed_bipartite⟩, ⟨_, mixed_triangle_not_bipartite⟩⟩

end DomainsTest.Biology.Neuroscience.ConnectomeLaplacian
