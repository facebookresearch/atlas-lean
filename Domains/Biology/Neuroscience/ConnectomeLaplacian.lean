/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.LaplacianScore
public import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Zero-eigenvalue multiplicity and bipartiteness of the normalized connectome Laplacian

For a weighted undirected structural connectome with positive nodal strengths, the
zero-eigenvalue multiplicity of its symmetric normalized Laplacian equals the number of
connected components, and the top eigenvalue hits `2` if and only if some component is
bipartite.

## Main results

* `Connectome.posWeightGraph` is the positive-weight graph.
* `Connectome.IsBipartiteComponent` describes a bipartite connected component.
* `Connectome.normalizedLaplacian_spectrum` relates the kernel and extremal eigenvalues
  to connectivity and bipartiteness.

Source: F. R. K. Chung, *Spectral Graph Theory*, CBMS 92, AMS, 1997, Ch. 1, §1.2–1.4,
Lemma 1.7. <https://doi.org/10.1090/cbms/092>
-/

namespace Connectome

open Matrix

/-- The positive-weight connectome graph: the simple graph on the regions whose edges join
distinct regions of strictly positive weight. -/
def posWeightGraph {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) :
    SimpleGraph V :=
  EndpointMapMultigraph.underlyingGraph (fun p : { p : V × V // 0 < W p.1 p.2 } => p.val.1)
    fun p => p.val.2

/-- A connected component of the positive-weight connectome graph is bipartite when its
regions split into two nonempty disjoint sets covering exactly the component, with every
positive-weight pair running strictly between the two sets. -/
def IsBipartiteComponent {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (c : (posWeightGraph W).ConnectedComponent) : Prop :=
  ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    (∀ v, v ∈ A ∨ v ∈ B ↔ (posWeightGraph W).connectedComponentMk v = c) ∧
    ∀ u v, 0 < W u v → (u ∈ A → v ∈ B) ∧ (u ∈ B → v ∈ A)

private theorem laplacian_positive_edges {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (hw : ∀ u v, 0 ≤ W u v) :
    WeightedGraphSignal.laplacian W = EndpointMapMultigraph.laplacian
      (fun p : {p : V × V // 0 < W p.1 p.2} => p.val.1) (fun p => p.val.2)
      (fun p => W p.val.1 p.val.2 / 2) := by
  classical
  rw [WeightedGraphSignal.laplacian_eq_endpoint W hW]
  ext i j
  rw [EndpointMapMultigraph.laplacian_apply, EndpointMapMultigraph.laplacian_apply]
  let f : V × V → ℝ := fun p => W p.1 p.2 / 2 *
    EndpointMapMultigraph.orientedIncidence Prod.fst Prod.snd i p *
    EndpointMapMultigraph.orientedIncidence Prod.fst Prod.snd j p
  change (∑ p : V × V, f p) = ∑ p : {p : V × V // 0 < W p.1 p.2}, f p.val
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : V × V => 0 < W p.1 p.2)
    (by simp) f]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p _ hp
  have hz : W p.1 p.2 = 0 := le_antisymm (le_of_not_gt (by simpa using hp)) (hw _ _)
  simp [f, hz]

private theorem positive_edges_loopless {V : Type*}
    (W : Matrix V V ℝ) (hdiag : ∀ i, W i i = 0)
    (p : {p : V × V // 0 < W p.1 p.2}) : p.val.1 ≠ p.val.2 := by
  intro h
  have hp := p.property
  rw [h, hdiag] at hp
  exact (lt_irrefl 0) hp

private theorem invSqrtDegree_det {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hd : ∀ v, 0 < WeightedGraphSignal.degree W v) :
    IsUnit (WeightedGraphSignal.invSqrtDegree W).det := by
  rw [WeightedGraphSignal.invSqrtDegree, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun v _ => inv_ne_zero (Real.sqrt_pos.mpr (hd v)).ne'

private theorem kernel_dimension {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (hw : ∀ u v, 0 ≤ W u v)
    (hdiag : ∀ i, W i i = 0) (hd : ∀ v, 0 < WeightedGraphSignal.degree W v) :
    Module.finrank ℝ (WeightedGraphSignal.normalized W).mulVecLin.ker =
      Nat.card (posWeightGraph W).ConnectedComponent := by
  classical
  have hdet := invSqrtDegree_det W hd
  have hrank : (WeightedGraphSignal.normalized W).rank =
      (WeightedGraphSignal.laplacian W).rank := by
    rw [WeightedGraphSignal.normalized,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet]
  have hc := EndpointMapMultigraph.rank_laplacian_add_card_connectedComponent
    (fun p : {p : V × V // 0 < W p.1 p.2} => p.val.1) (fun p => p.val.2)
    (w := fun p => W p.val.1 p.val.2 / 2)
    (fun p => half_pos p.property) (positive_edges_loopless W hdiag)
  rw [← laplacian_positive_edges W hW hw] at hc
  have hn := LinearMap.finrank_range_add_finrank_ker
    (WeightedGraphSignal.normalized W).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hn
  change (WeightedGraphSignal.normalized W).rank + _ = _ at hn
  rw [hrank] at hn
  change (WeightedGraphSignal.laplacian W).rank +
    Nat.card (posWeightGraph W).ConnectedComponent = _ at hc
  omega

private theorem normalized_kernel_iff {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (hw : ∀ u v, 0 ≤ W u v)
    (hdiag : ∀ i, W i i = 0) (hd : ∀ v, 0 < WeightedGraphSignal.degree W v)
    (x : V → ℝ) :
    WeightedGraphSignal.normalized W *ᵥ x = 0 ↔
      ∀ u v, (posWeightGraph W).Reachable u v →
        x u / √(WeightedGraphSignal.degree W u) =
          x v / √(WeightedGraphSignal.degree W v) := by
  classical
  rw [WeightedGraphSignal.normalized, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  have hinj := Matrix.mulVec_injective_of_det_ne_zero
    (isUnit_iff_ne_zero.mp (invSqrtDegree_det W hd))
  rw [← Matrix.mulVec_zero (WeightedGraphSignal.invSqrtDegree W), hinj.eq_iff]
  rw [laplacian_positive_edges W hW hw,
    EndpointMapMultigraph.laplacian_mulVec_eq_zero_iff _ _
      (fun p => half_pos p.property) (positive_edges_loopless W hdiag)]
  simp only [WeightedGraphSignal.invSqrtDegree, Matrix.mulVec_diagonal, div_eq_inv_mul]
  rfl

private theorem euclidean_kernel_dimension {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) :
    Module.finrank ℝ M.toEuclideanLin.ker = Module.finrank ℝ M.mulVecLin.ker := by
  let e : M.mulVecLin.ker ≃ₗ[ℝ] M.toEuclideanLin.ker :=
    { toFun := fun x => ⟨WithLp.toLp 2 x.val, by
        change WithLp.toLp 2 (M *ᵥ x.val) = 0
        exact congrArg (WithLp.toLp 2) x.property⟩
      invFun := fun x => ⟨WithLp.ofLp x.val, by
        exact congrArg WithLp.ofLp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.symm

private theorem second_positive_iff {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (hw : ∀ u v, 0 ≤ W u v)
    (hdiag : ∀ i, W i i = 0) (hd : ∀ v, 0 < WeightedGraphSignal.degree W v)
    (hN : 2 ≤ Fintype.card V) :
    (0 < (WeightedGraphSignal.normalized_symmetric W hW).eigenvalues finrank_euclideanSpace
      ⟨Fintype.card V - 2, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hN) Nat.zero_lt_two⟩) ↔
      (posWeightGraph W).Connected := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let hT := WeightedGraphSignal.normalized_symmetric W hW
  let Λ := hT.eigenvalues finrank_euclideanSpace
  let k : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  let z : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have hnonneg (i) : 0 ≤ Λ i := (WeightedGraphSignal.eigenvalues_mem_Icc W hW hw hd i).1
  have hz : Λ z = 0 := by
    obtain ⟨i, hi⟩ := WeightedGraphSignal.exists_eigenvalue_zero W hW hd
    have hle : Λ z ≤ Λ i := hT.eigenvalues_antitone finrank_euclideanSpace (by
      apply Fin.le_def.mpr
      have := i.isLt
      dsimp [z]
      omega)
    exact le_antisymm (hi ▸ hle) (hnonneg z)
  have hc : (Finset.univ.filter fun i => Λ i = 0).card =
      Nat.card (posWeightGraph W).ConnectedComponent := by
    have he := hT.card_filter_eigenvalues_eq finrank_euclideanSpace (0 : ℝ)
    rw [Module.End.eigenspace_zero, euclidean_kernel_dimension,
      kernel_dimension W hW hw hdiag hd] at he
    exact he
  rw [← SimpleGraph.card_connectedComponent_eq_one_iff, ← hc]
  change 0 < Λ k ↔ _
  constructor
  · intro hk
    have hs : (Finset.univ.filter fun i => Λ i = 0) = {z} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi
        apply Fin.ext
        have hlt : ¬ i.val ≤ k.val := by
          intro h
          have hle := hT.eigenvalues_antitone finrank_euclideanSpace (Fin.le_def.mpr h)
          change Λ k ≤ Λ i at hle
          rw [hi] at hle
          exact (not_le_of_gt hk) hle
        have := i.isLt
        dsimp [k, z] at *
        omega
      · rintro rfl
        exact hz
    rw [hs, Finset.card_singleton]
  · intro hc1
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
    have hzmem : z ∈ Finset.univ.filter fun i => Λ i = 0 := by simp [hz]
    have hzi : z = i := by simpa [hi] using hzmem
    apply lt_of_le_of_ne (hnonneg k)
    intro hk
    have hkmem : k ∈ Finset.univ.filter fun i => Λ i = 0 := by simp [hk.symm]
    have hki : k = i := by simpa [hi] using hkmem
    have he := congrArg Fin.val (hki.trans hzi.symm)
    dsimp [k, z] at he
    omega

private theorem connected_kernel_generator {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (hw : ∀ u v, 0 ≤ W u v)
    (hdiag : ∀ i, W i i = 0) (hd : ∀ v, 0 < WeightedGraphSignal.degree W v)
    (hconn : (posWeightGraph W).Connected) (x : V → ℝ) :
    WeightedGraphSignal.normalized W *ᵥ x = 0 ↔
      ∃ c : ℝ, x = c • (‖WeightedGraphSignal.scaled W 1‖⁻¹ •
        ⇑(WeightedGraphSignal.scaled W 1)) := by
  classical
  constructor
  · intro hx
    obtain ⟨v₀⟩ := hconn.nonempty
    let a := x v₀ / √(WeightedGraphSignal.degree W v₀)
    have hx' : x = a • ⇑(WeightedGraphSignal.scaled W 1) := by
      funext v
      have hv := (normalized_kernel_iff W hW hw hdiag hd x).mp hx v v₀
        (hconn.preconnected v v₀)
      have he := (div_eq_iff (Real.sqrt_pos.mpr (hd v)).ne').mp hv
      simpa [WeightedGraphSignal.scaled, a, mul_comm] using he
    have hn : ‖WeightedGraphSignal.scaled W 1‖ ≠ 0 := by
      intro hz
      have he := WeightedGraphSignal.norm_scaled_sq W (fun v => (hd v).le) 1
      rw [hz] at he
      have hsum : 0 < ∑ v, WeightedGraphSignal.degree W v * (1 : V → ℝ) v ^ 2 :=
        Finset.sum_pos (fun v _ => by simpa using hd v) ⟨v₀, Finset.mem_univ _⟩
      simp only [zero_pow (by decide : 2 ≠ 0)] at he
      exact (ne_of_gt hsum) he.symm
    refine ⟨a * ‖WeightedGraphSignal.scaled W 1‖, ?_⟩
    rw [← smul_assoc, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
    exact hx'
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul,
      WeightedGraphSignal.normalized_mulVec_scaled_one W hW hd, smul_zero, smul_zero]

private theorem positive_adjacency {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (hdiag : ∀ i, W i i = 0) (u v : V) :
    (posWeightGraph W).Adj u v ↔ 0 < W u v := by
  rw [posWeightGraph, EndpointMapMultigraph.underlyingGraph_adj]
  constructor
  · rintro ⟨_, p, hp | hp⟩
    · obtain ⟨hu, hv⟩ := hp
      simpa [← hu, ← hv] using p.property
    · obtain ⟨hv, hu⟩ := hp
      simpa [← hu, ← hv, hW.apply] using p.property
  · intro h
    refine ⟨?_, ⟨(u, v), h⟩, Or.inl ⟨rfl, rfl⟩⟩
    rintro rfl
    rw [hdiag] at h
    exact (lt_irrefl 0) h

private theorem alternating_values {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (hdiag : ∀ i, W i i = 0)
    (g : V → ℝ) (hg : ∀ u v, 0 < W u v → g u = -g v)
    (u v : V) (h : (posWeightGraph W).Reachable u v) :
    g v = g u ∨ g v = -g u := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    have he := hg _ _ ((positive_adjacency W hW hdiag _ _).mp hbc)
    rcases ih with ih | ih
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

private theorem bipartite_of_alternating {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (hw : ∀ u v, 0 ≤ W u v)
    (hdiag : ∀ i, W i i = 0) (hd : ∀ v, 0 < WeightedGraphSignal.degree W v)
    (g : V → ℝ) (hg0 : g ≠ 0) (hg : ∀ u v, 0 < W u v → g u = -g v) :
    ∃ c : (posWeightGraph W).ConnectedComponent, IsBipartiteComponent W c := by
  classical
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hg0
  let c := (posWeightGraph W).connectedComponentMk u
  let A : Set V := {v | (posWeightGraph W).connectedComponentMk v = c ∧ g v = g u}
  let B : Set V := {v | (posWeightGraph W).connectedComponentMk v = c ∧ g v = -g u}
  have hcomp (v w) (h : 0 < W v w) :
      (posWeightGraph W).connectedComponentMk v = (posWeightGraph W).connectedComponentMk w :=
    SimpleGraph.ConnectedComponent.sound ((positive_adjacency W hW hdiag v w).mpr h).reachable
  obtain ⟨v, _, hv⟩ := (Finset.sum_pos_iff_of_nonneg (fun v _ => hw u v)).mp (hd u)
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro v ⟨_, ha⟩ ⟨_, hb⟩
    apply hu
    change g u = 0
    linarith
  refine ⟨c, A, B, ⟨u, rfl, rfl⟩, ⟨v, (hcomp u v hv).symm, ?_⟩, hdis, ?_, ?_⟩
  · have he := hg u v hv
    linarith
  · intro v
    constructor
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    · intro hc
      have hr : (posWeightGraph W).Reachable u v :=
        SimpleGraph.ConnectedComponent.exact hc.symm
      rcases alternating_values W hW hdiag g hg u v hr with ha | hb
      · exact Or.inl ⟨hc, ha⟩
      · exact Or.inr ⟨hc, hb⟩
  · intro v w hvw
    have he := hg v w hvw
    have hc := hcomp v w hvw
    constructor
    · rintro ⟨hv, ha⟩
      exact ⟨hc.symm.trans hv, by linarith⟩
    · rintro ⟨hv, hb⟩
      exact ⟨hc.symm.trans hv, by linarith⟩

private theorem alternating_of_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm)
    (c : (posWeightGraph W).ConnectedComponent) (hc : IsBipartiteComponent W c) :
    ∃ g : V → ℝ, g ≠ 0 ∧ ∀ u v, 0 < W u v → g u = -g v := by
  classical
  obtain ⟨A, B, hA, _, hdis, _, hedge⟩ := hc
  let g : V → ℝ := fun v => if v ∈ A then 1 else if v ∈ B then -1 else 0
  have hAB (v) : v ∈ A → v ∉ B := fun ha hb => Set.disjoint_left.mp hdis ha hb
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hA
    intro h
    have := congrFun h u
    simp [g, hu] at this
  · intro u v h
    have h' : 0 < W v u := by simpa [hW.apply] using h
    by_cases huA : u ∈ A
    · have hvB := (hedge u v h).1 huA
      have hvA : v ∉ A := fun hv => hAB v hv hvB
      simp [g, huA, hvA, hvB]
    · by_cases huB : u ∈ B
      · have hvA := (hedge u v h).2 huB
        simp [g, huA, huB, hvA]
      · have hvA : v ∉ A := fun hv => huB ((hedge v u h').1 hv)
        have hvB : v ∉ B := fun hv => huA ((hedge v u h').2 hv)
        simp [g, huA, huB, hvA, hvB]

private theorem laplacian_alternating {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hw : ∀ u v, 0 ≤ W u v) (g : V → ℝ)
    (hg : ∀ u v, 0 < W u v → g u = -g v) :
    WeightedGraphSignal.laplacian W *ᵥ g =
      (2 : ℝ) • (Matrix.diagonal (WeightedGraphSignal.degree W) *ᵥ g) := by
  classical
  have he (u v) : W u v * g v = -(W u v * g u) := by
    by_cases h : 0 < W u v
    · have hh := hg u v h
      nlinarith
    · have hz : W u v = 0 := le_antisymm (le_of_not_gt h) (hw u v)
      simp [hz]
  rw [WeightedGraphSignal.laplacian, Matrix.sub_mulVec]
  funext u
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  change WeightedGraphSignal.degree W u * g u - (∑ v, W u v * g v) =
    2 * (WeightedGraphSignal.degree W u * g u)
  simp only [he, Finset.sum_neg_distrib, ← Finset.sum_mul]
  rw [← WeightedGraphSignal.degree]
  ring

private theorem upper_energy_equality {V : Type*} [Fintype V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (hw : ∀ u v, 0 ≤ W u v) (g : V → ℝ) :
    WeightedGraphSignal.edgeEnergy W g =
      2 * ∑ u, WeightedGraphSignal.degree W u * g u ^ 2 ↔
      ∀ u v, 0 < W u v → g u = -g v := by
  classical
  let P : ℝ := ∑ u, ∑ v, W u v * (g u + g v) ^ 2
  let M : ℝ := ∑ u, ∑ v, W u v * (g u - g v) ^ 2
  let D : ℝ := ∑ u, WeightedGraphSignal.degree W u * g u ^ 2
  have hrow : (∑ u, ∑ v, W u v * g u ^ 2) = D := by
    simp [D, WeightedGraphSignal.degree, Finset.sum_mul]
  have hcol : (∑ u, ∑ v, W u v * g v ^ 2) = D := by
    rw [Finset.sum_comm]
    simpa only [hW.apply] using hrow
  have hbalance : M + P = 4 * D := by
    calc M + P = ∑ u, ∑ v,
        (W u v * (g u - g v) ^ 2 + W u v * (g u + g v) ^ 2) := by
          simp only [M, P, Finset.sum_add_distrib]
      _ = ∑ u, ∑ v, 2 * (W u v * g u ^ 2 + W u v * g v ^ 2) := by
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          ring
      _ = 4 * D := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hrow, hcol]
          ring
  have hzero : P = 0 ↔ ∀ u v, 0 < W u v → g u = -g v := by
    constructor
    · intro h
      have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => Finset.sum_nonneg
        fun v _ => mul_nonneg (hw u v) (sq_nonneg (g u + g v)))).mp h
      intro u v huv
      have hv := (Finset.sum_eq_zero_iff_of_nonneg
        (fun v _ => mul_nonneg (hw u v) (sq_nonneg (g u + g v)))).mp (hu u (Finset.mem_univ _))
      have he := (mul_eq_zero.mp (hv v (Finset.mem_univ _))).resolve_left huv.ne'
      have he' := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp he
      linarith
    · intro h
      apply Finset.sum_eq_zero
      intro u _
      apply Finset.sum_eq_zero
      intro v _
      by_cases huv : 0 < W u v
      · have he := h u v huv
        simp [he]
      · have hz : W u v = 0 := le_antisymm (le_of_not_gt huv) (hw u v)
        simp [hz]
  change M / 2 = 2 * D ↔ _
  rw [← hzero]
  constructor <;> intro h <;> linarith

private theorem top_eigenvalue_iff {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (hw : ∀ u v, 0 ≤ W u v)
    (hdiag : ∀ i, W i i = 0) (hd : ∀ v, 0 < WeightedGraphSignal.degree W v)
    (hN : 2 ≤ Fintype.card V) :
    (WeightedGraphSignal.normalized_symmetric W hW).eigenvalues finrank_euclideanSpace
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩ = 2 ↔
      ∃ c : (posWeightGraph W).ConnectedComponent, IsBipartiteComponent W c := by
  classical
  let hT := WeightedGraphSignal.normalized_symmetric W hW
  let z : Fin (Fintype.card V) := ⟨0, by omega⟩
  constructor
  · intro htop
    let x := hT.eigenvectorBasis finrank_euclideanSpace z
    let g : V → ℝ := fun v => x v / √(WeightedGraphSignal.degree W v)
    have hx : WeightedGraphSignal.scaled W g = x := by
      ext v
      change √(WeightedGraphSignal.degree W v) * (x v / √(WeightedGraphSignal.degree W v)) = x v
      exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hd v)).ne'
    have hx0 : x ≠ 0 := (hT.hasEigenvector_eigenvectorBasis finrank_euclideanSpace z).2
    have hg0 : g ≠ 0 := by
      intro hg
      apply hx0
      rw [← hx, hg]
      ext v
      simp [WeightedGraphSignal.scaled]
    have he : WeightedGraphSignal.normalized W *ᵥ ⇑x = (2 : ℝ) • ⇑x := by
      have he := hT.apply_eigenvectorBasis finrank_euclideanSpace z
      change _ = (hT.eigenvalues finrank_euclideanSpace z) • x at he
      rw [htop] at he
      exact congrArg WithLp.ofLp he
    have hL := (WeightedGraphSignal.normalized_eigen_eq_iff W hd g 2).mp (hx ▸ he)
    have henergy : WeightedGraphSignal.edgeEnergy W g =
        2 * ∑ u, WeightedGraphSignal.degree W u * g u ^ 2 := by
      rw [← WeightedGraphSignal.quadratic_eq_edgeEnergy W hW, hL, dotProduct_smul,
        smul_eq_mul]
      congr 1
      simp only [dotProduct, Matrix.mulVec_diagonal]
      apply Finset.sum_congr rfl
      intro u _
      ring
    exact bipartite_of_alternating W hW hw hdiag hd g hg0
      ((upper_energy_equality W hW hw g).mp henergy)
  · rintro ⟨c, hc⟩
    obtain ⟨g, hg0, hg⟩ := alternating_of_bipartite W hW c hc
    have he := (WeightedGraphSignal.normalized_eigen_eq_iff W hd g 2).mpr
      (laplacian_alternating W hw g hg)
    have hx0 : WeightedGraphSignal.scaled W g ≠ 0 := by
      intro hx
      apply hg0
      funext v
      have hv := congrArg (fun x : EuclideanSpace ℝ V => x v) hx
      have hs : √(WeightedGraphSignal.degree W v) * g v = 0 := hv
      exact (mul_eq_zero.mp hs).resolve_left (Real.sqrt_pos.mpr (hd v)).ne'
    have he' : (WeightedGraphSignal.normalized W).toEuclideanLin
        (WeightedGraphSignal.scaled W g) = (2 : ℝ) • WeightedGraphSignal.scaled W g :=
      congrArg (WithLp.toLp 2) he
    obtain ⟨i, hi⟩ := hT.exists_eigenvalues_eq finrank_euclideanSpace
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he', hx0⟩)
    have hle := hT.eigenvalues_antitone finrank_euclideanSpace
      (show z ≤ i from Fin.le_def.mpr (Nat.zero_le _))
    exact le_antisymm (WeightedGraphSignal.eigenvalues_mem_Icc W hW hw hd z).2 (hi ▸ hle)

/-- Zero-eigenvalue multiplicity and bipartiteness of the normalized connectome Laplacian.

On a finite vertex type with at least two regions, for symmetric nonnegative weights with
zero diagonal and strictly positive nodal strengths, the kernel dimension of the symmetric
normalized Laplacian `𝓛 = D⁻¹ᐟ²(D - W)D⁻¹ᐟ²` equals the number of connected components of
the positive-weight connectome graph; the second-smallest eigenvalue is positive iff the
graph is connected, in which case `D¹ᐟ² 1 / ‖D¹ᐟ² 1‖` spans the kernel; and the largest
eigenvalue equals `2` iff some connected component is bipartite. Eigenvalues are indexed
in decreasing order, so the second-smallest is at index `N - 2` and the largest at `0`.

Source: F. R. K. Chung, *Spectral Graph Theory*, CBMS 92, AMS, 1997, Ch. 1, §1.2–1.4,
Lemma 1.7. <https://doi.org/10.1090/cbms/092> -/
public theorem normalizedLaplacian_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (hw : ∀ u v, 0 ≤ W u v)
    (hdiag : ∀ i, W i i = 0) (hd : ∀ v, 0 < WeightedGraphSignal.degree W v)
    (hN : 2 ≤ Fintype.card V) :
    Module.finrank ℝ (WeightedGraphSignal.normalized W).mulVecLin.ker =
        Nat.card (posWeightGraph W).ConnectedComponent
      ∧ (0 < (WeightedGraphSignal.normalized_symmetric W hW).eigenvalues
          finrank_euclideanSpace
          ⟨Fintype.card V - 2, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hN) Nat.zero_lt_two⟩ ↔
          (posWeightGraph W).Connected)
      ∧ ((posWeightGraph W).Connected →
          ∀ x : V → ℝ, (WeightedGraphSignal.normalized W) *ᵥ x = 0 ↔
            ∃ c : ℝ, x = c • (‖WeightedGraphSignal.scaled W 1‖⁻¹ •
              ⇑(WeightedGraphSignal.scaled W 1)))
      ∧ ((WeightedGraphSignal.normalized_symmetric W hW).eigenvalues
            finrank_euclideanSpace ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩ = 2 ↔
          ∃ c : (posWeightGraph W).ConnectedComponent, IsBipartiteComponent W c)
    := by
  refine ⟨kernel_dimension W hW hw hdiag hd,
    second_positive_iff W hW hw hdiag hd hN,
    connected_kernel_generator W hW hw hdiag hd,
    top_eigenvalue_iff W hW hw hdiag hd hN⟩

end Connectome
