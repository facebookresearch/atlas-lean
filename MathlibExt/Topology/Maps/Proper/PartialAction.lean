/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Properness of partial-action maps via filters

Let `D ⊆ G × X` be closed and `act : D → X`. The map `φ d = (act d, d.2) : D → X × X`
is proper if and only if every nontrivial filter on `D` along which `d.2` and `act d`
converge has a nontrivial refinement along which the `G`-coordinate `d.1` converges.
This is the partial-action analogue of
`properSMul_iff_continuousSMul_ultrafilter_tendsto` for group actions.

## Main declarations

* `isProperMap_partialActionMap_iff`
-/

@[expose] public section

open Filter Set Topology

/-- For a closed `D ⊆ G × X` with `X` a T2 space and `φ d = (act d, d.2)` continuous,
`φ` is proper if and only if every nontrivial filter along which `d.2` and `act d`
converge has a nontrivial refinement along which the `G`-coordinate converges. -/
theorem isProperMap_partialActionMap_iff
    {G X : Type*} [TopologicalSpace G] [TopologicalSpace X]
    [T2Space X]
    (D : Set (G × X)) (hD : IsClosed D) (act : D → X) (φ : D → X × X)
    (hφ : φ = fun d => (act d, d.1.2)) (hcont : Continuous φ) :
    IsProperMap φ ↔
      ∀ (l : Filter D) [NeBot l] (a b : X),
        Tendsto (fun d => d.1.2) l (𝓝 a) → Tendsto act l (𝓝 b) →
        ∃ (m : Filter D), NeBot m ∧ m ≤ l ∧
          ∃ g : G, Tendsto (fun d => d.1.1) m (𝓝 g) := by
  constructor
  · intro hp l hl a b hx hy
    have hprod : Tendsto φ l (𝓝 (b, a)) := by
      rw [hφ, nhds_prod_eq]
      exact hy.prodMk hx
    have hmcp : MapClusterPt (b, a) l φ := hprod.mapClusterPt
    rcases hp.clusterPt_of_mapClusterPt hmcp with ⟨d, _, hd⟩
    rcases clusterPt_iff_ultrafilter.1 hd with ⟨u, hul, hud⟩
    refine ⟨u, inferInstance, hul, d.1.1, ?_⟩
    have hud' : Tendsto id (u : Filter D) (𝓝 d) := by
      simpa only [tendsto_id'] using hud
    exact (continuousAt_subtype_val.tendsto.comp hud').fst_nhds
  · intro h
    refine ⟨hcont, ?_⟩
    intro l z hz
    rcases mapClusterPt_iff_ultrafilter.1 hz with ⟨u, hul, huφ⟩
    have hux : Tendsto (fun d : D => d.1.2) (u : Filter D) (𝓝 z.2) := by
      rw [hφ] at huφ
      exact huφ.snd_nhds
    have huy : Tendsto act (u : Filter D) (𝓝 z.1) := by
      rw [hφ] at huφ
      exact huφ.fst_nhds
    rcases h (u : Filter D) z.2 z.1 hux huy with ⟨m, hm, hmu, g, hmg⟩
    have hm_eq : m = (u : Filter D) := u.unique hmu hm
    have hmx : Tendsto (fun d : D => d.1.2) m (𝓝 z.2) := hux.mono_left hm_eq.le
    have hmpair : Tendsto (fun d : D => d.1) m (𝓝 (g, z.2)) := by
      rw [nhds_prod_eq]
      exact hmg.prodMk hmx
    have hpairD : (g, z.2) ∈ D := by
      exact hD.mem_of_tendsto hmpair (Eventually.of_forall fun d => d.2)
    let d : D := ⟨(g, z.2), hpairD⟩
    have hmd : Tendsto id m (𝓝 d) := by
      rw [tendsto_subtype_rng]
      exact hmpair
    refine ⟨d, ?_, ?_⟩
    · have hφd : Tendsto φ m (𝓝 (φ d)) := (hcont.tendsto d).comp hmd
      have huz : Tendsto φ m (𝓝 z) := huφ.mono_left hm_eq.le
      exact tendsto_nhds_unique hφd huz
    · have hcluster : ClusterPt d m := hmd.mapClusterPt
      exact hcluster.mono (hm_eq.le.trans hul)
