/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Closest network proximity and its degree-matched z-score

For a finite connected undirected simple graph `G = (V, E)` with shortest-path distance
`G.dist : V → V → ℕ` and two nonempty finite vertex sets `C, T ⊆ V`, the symmetric closest
network proximity of Zhou et al. (2020), Eq. (1), is

  `⟨d_{CT}⟩ = (∑ c ∈ C, min_{t ∈ T} d(c, t) + ∑ t ∈ T, min_{c ∈ C} d(c, t)) / (|C| + |T|)`.

This symmetric formula averages nearest-neighbor distances in both directions, in contrast to the
related directional closest measure of Guney et al. (2016), which averages only from targets in
`T` to `C`.

Given `B` reference pairs `(C_b, T_b)` whose degree multisets match those of `C` and `T`, let
`d̄_r` and `σ_r` be their empirical mean and population standard deviation. When `σ_r > 0`, the
proximity z-score of Zhou et al. (2020), Eq. (2), is

  `Z_{d_{CT}} = (⟨d_{CT}⟩ - d̄_r) / σ_r`.

When `σ_r = 0`—for example when `C = T = V`, so every degree-matched draw returns `(V, V)` and
all reference proximities vanish—the z-score is undefined (`none`).

## Conventions

* `vertexSetDist G u S` is `min_{s ∈ S} G.dist u s` for nonempty `S` and `0` for `S = ∅`.
* `closestProximity G C T` is defined for all `C T : Finset V`; its intended domain is nonempty
  `C` and `T` (if `C = ∅` or `T = ∅`, it takes the junk value `0`, since `vertexSetDist` returns
  `0` on the empty set and `0 / 0 = 0`). Theorems that require nonemptiness—in particular the
  vanishing characterization `closestProximity_eq_zero_iff`—state `C.Nonempty` and `T.Nonempty`
  explicitly.
* `HasSameDegreeMultiset` models exact equality of vertex-degree multisets, which is a strict
  specialization of Zhou et al.'s "similar degree distributions" (it does not formalize
  approximate degree binning or a probabilistic random-sampling law).
* `nullProximityMean` is the uniform empirical average `(∑ b : Fin B, d_b) / B` (equal to
  `Finset.univ.expect` of the draw proximities). `nullProximityStd` uses the `1 / B` population
  variance normalization `√((∑ b : Fin B, (d_b - d̄_r) ^ 2) / B)`. For `0 < B`,
  `nullProximityStd G draws = 0` holds exactly when the reference proximities are constant across
  all `B` draws.
* `empiricalLowerTailFraction` is the descriptive lower-tail fraction
  `(Finset.univ.filter fun b => d_b ≤ ⟨d_{CT}⟩).card / B`, counting ties with `≤` and without a
  `(k + 1) / (B + 1)` correction. No probabilistic null sampling model or finite-sample
  calibration guarantee is assumed.
* `IsProximal` is the deterministic threshold classification rule requiring a degree-matched
  sample (`IsDegreeMatchedSample G C T draws`), a defined z-score strictly below `zThresh`, and
  `empiricalLowerTailFraction` strictly below `pThresh`, defaulting to Zhou et al.'s cutoffs
  `zThresh = -3 / 2` and `pThresh = 1 / 20`. The raw summary functions (`nullProximityMean`,
  `nullProximityStd`, `proximityZScore`, `empiricalLowerTailFraction`) remain defined for
  arbitrary draw families for reusability.

## Main definitions

* `SimpleGraph.NetworkProximity.vertexSetDist`: shortest-path distance from a vertex to a finite
  vertex set.
* `SimpleGraph.NetworkProximity.closestProximity`: the symmetric closest network proximity
  `⟨d_{CT}⟩`.
* `SimpleGraph.NetworkProximity.HasSameDegreeMultiset` and
  `SimpleGraph.NetworkProximity.IsDegreeMatchedSample`: exact degree-multiset matching for vertex
  sets and reference samples.
* `SimpleGraph.NetworkProximity.nullProximityMean`,
  `SimpleGraph.NetworkProximity.nullProximityStd`, and
  `SimpleGraph.NetworkProximity.proximityZScore`: empirical summary statistics and `Option ℝ`
  z-score.
* `SimpleGraph.NetworkProximity.empiricalLowerTailFraction` and
  `SimpleGraph.NetworkProximity.IsProximal`: descriptive lower-tail fraction and degree-matched
  threshold classification.

## Main results

* `SimpleGraph.NetworkProximity.closestProximity_comm`: symmetry `⟨d_{CT}⟩ = ⟨d_{TC}⟩`.
* `SimpleGraph.NetworkProximity.closestProximity_nonneg`: nonnegativity `0 ≤ ⟨d_{CT}⟩`.
* `SimpleGraph.NetworkProximity.closestProximity_eq_zero_iff`: on a connected graph, for nonempty
  `C` and `T`, `⟨d_{CT}⟩ = 0 ↔ C = T`.
* `SimpleGraph.NetworkProximity.closestProximity_le_diam`: on a connected finite graph,
  `⟨d_{CT}⟩ ≤ G.diam`.
* `SimpleGraph.NetworkProximity.proximityZScore_univ_eq_none`: when `C = T = univ`, every
  degree-matched sample has constant zero proximity, zero standard deviation, and no z-score.
* `SimpleGraph.NetworkProximity.not_isProximal_univ`: full-graph sets `C = T = univ` are never
  classified as proximal under any sample `draws`.

## References

* Y. Zhou, Y. Hou, J. Shen, Y. Huang, W. Martin, and F. Cheng, *Network-based drug repurposing
  for novel coronavirus 2019-nCoV/SARS-CoV-2*, Cell Discovery 6 (2020), 14, Methods, "Network
  proximity measure", Eqs. (1)–(2). <https://doi.org/10.1038/s41421-020-0153-3>
* E. Guney, J. Menche, M. Vidal, and A.-L. Barabási, *Network-based in silico drug efficacy
  screening*, Nature Communications 7 (2016), 10331 (related directional closest proximity).
  <https://doi.org/10.1038/ncomms10331>
-/

open scoped BigOperators

@[expose] public section

namespace SimpleGraph.NetworkProximity

variable {V : Type*}

/-- Shortest-path distance from a vertex `u` to a finite vertex set `S` in `G`:
`min_{s ∈ S} G.dist u s` when `S` is nonempty, and `0` when `S = ∅`. -/
noncomputable def vertexSetDist (G : SimpleGraph V) (u : V) (S : Finset V) : ℕ :=
  if hS : S.Nonempty then (S.image (G.dist u)).min' (hS.image (G.dist u)) else 0

@[simp]
theorem vertexSetDist_empty (G : SimpleGraph V) (u : V) :
    vertexSetDist G u ∅ = 0 := by
  simp [vertexSetDist]

theorem vertexSetDist_of_nonempty (G : SimpleGraph V) (u : V) {S : Finset V} (hS : S.Nonempty) :
    vertexSetDist G u S = (S.image (G.dist u)).min' (hS.image (G.dist u)) := by
  simp [vertexSetDist, hS]

theorem vertexSetDist_le_dist (G : SimpleGraph V) (u : V) {s : V} {S : Finset V} (hs : s ∈ S) :
    vertexSetDist G u S ≤ G.dist u s := by
  have hS : S.Nonempty := ⟨s, hs⟩
  rw [vertexSetDist_of_nonempty G u hS]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem (G.dist u) hs)

theorem exists_mem_vertexSetDist_eq (G : SimpleGraph V) (u : V) {S : Finset V} (hS : S.Nonempty) :
    ∃ s ∈ S, G.dist u s = vertexSetDist G u S := by
  rw [vertexSetDist_of_nonempty G u hS]
  exact Finset.mem_image.mp (Finset.min'_mem _ _)

theorem le_vertexSetDist_iff (G : SimpleGraph V) (u : V) {S : Finset V} (hS : S.Nonempty)
    {k : ℕ} : k ≤ vertexSetDist G u S ↔ ∀ s ∈ S, k ≤ G.dist u s := by
  rw [vertexSetDist_of_nonempty G u hS, Finset.le_min'_iff]
  simp

theorem vertexSetDist_eq_zero_of_mem (G : SimpleGraph V) {u : V} {S : Finset V} (hu : u ∈ S) :
    vertexSetDist G u S = 0 := by
  have hle := vertexSetDist_le_dist G u hu
  simpa using hle

/-- In a connected graph, the shortest-path distance from `u` to a nonempty finite vertex set `S`
is `0` if and only if `u ∈ S`. -/
theorem vertexSetDist_eq_zero_iff {G : SimpleGraph V} (hconn : G.Connected) (u : V)
    {S : Finset V} (hS : S.Nonempty) :
    vertexSetDist G u S = 0 ↔ u ∈ S := by
  constructor
  · intro h0
    obtain ⟨s, hs, hdist⟩ := exists_mem_vertexSetDist_eq G u hS
    rw [h0] at hdist
    have hne : ¬ (u ≠ s ∧ G.Reachable u s) := by
      rwa [← G.dist_ne_zero_iff_ne_and_reachable, not_not]
    have hus : u = s := by
      by_contra h
      exact hne ⟨h, hconn u s⟩
    exact hus ▸ hs
  · exact vertexSetDist_eq_zero_of_mem G

theorem vertexSetDist_le_diam {G : SimpleGraph V} (hfin : G.ediam ≠ ⊤) (u : V) (S : Finset V) :
    vertexSetDist G u S ≤ G.diam := by
  by_cases hS : S.Nonempty
  · obtain ⟨s, hs⟩ := hS
    exact (vertexSetDist_le_dist G u hs).trans (G.dist_le_diam hfin)
  · simp [vertexSetDist, hS]

theorem vertexSetDist_map_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) (S : Finset V) :
    vertexSetDist H (e u) (S.map e.toEquiv.toEmbedding) = vertexSetDist G u S := by
  by_cases hS : S.Nonempty
  · have hSm : (S.map e.toEquiv.toEmbedding).Nonempty := hS.map
    rw [vertexSetDist_of_nonempty H _ hSm, vertexSetDist_of_nonempty G _ hS]
    have himg : (S.map e.toEquiv.toEmbedding).image (H.dist (e u)) = S.image (G.dist u) := by
      ext d
      simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨w, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨s, hs, (e.dist_eq u s).symm⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨e s, ⟨s, hs, rfl⟩, e.dist_eq u s⟩
    simp_rw [himg]
  · have hSm : ¬ (S.map e.toEquiv.toEmbedding).Nonempty := by
      simpa using hS
    simp [vertexSetDist, hS, hSm]

/-- **Closest network proximity** `⟨d_{CT}⟩` between two finite vertex sets `C` and `T` in a simple
graph `G`:

  `⟨d_{CT}⟩ = (∑ c ∈ C, min_{t ∈ T} d(c, t) + ∑ t ∈ T, min_{c ∈ C} d(c, t)) / (|C| + |T|)`.

The intended domain is a finite connected graph with nonempty `C` and `T` (if `C = ∅` or `T = ∅`,
the definition evaluates to the junk value `0`).

Source: Zhou et al., *Cell Discovery* 6 (2020), 14, Eq. (1). -/
noncomputable def closestProximity (G : SimpleGraph V) (C T : Finset V) : ℝ :=
  (∑ c ∈ C, (vertexSetDist G c T : ℝ) + ∑ t ∈ T, (vertexSetDist G t C : ℝ)) /
    ((C.card : ℝ) + (T.card : ℝ))

/-- Closest network proximity is symmetric in `C` and `T`. -/
theorem closestProximity_comm (G : SimpleGraph V) (C T : Finset V) :
    closestProximity G C T = closestProximity G T C := by
  simp only [closestProximity]
  rw [add_comm (∑ c ∈ C, (vertexSetDist G c T : ℝ)), add_comm (C.card : ℝ)]

/-- Closest network proximity is nonnegative. -/
theorem closestProximity_nonneg (G : SimpleGraph V) (C T : Finset V) :
    0 ≤ closestProximity G C T := by
  unfold closestProximity
  positivity

/-- Closest network proximity of a set with itself is `0`. -/
@[simp]
theorem closestProximity_self (G : SimpleGraph V) (C : Finset V) :
    closestProximity G C C = 0 := by
  unfold closestProximity
  have hsum : ∑ c ∈ C, (vertexSetDist G c C : ℝ) = 0 :=
    Finset.sum_eq_zero fun c hc => by simp [vertexSetDist_eq_zero_of_mem G hc]
  simp [hsum]

/-- On a connected graph, the closest network proximity between two nonempty finite vertex sets
`C` and `T` is `0` if and only if `C = T`. -/
theorem closestProximity_eq_zero_iff {G : SimpleGraph V} (hconn : G.Connected)
    {C T : Finset V} (hC : C.Nonempty) (hT : T.Nonempty) :
    closestProximity G C T = 0 ↔ C = T := by
  constructor
  · intro h0
    have hden : 0 < (C.card : ℝ) + (T.card : ℝ) := by
      have hCp : 0 < C.card := hC.card_pos
      have hTp : 0 < T.card := hT.card_pos
      positivity
    rw [closestProximity, div_eq_zero_iff] at h0
    have hsum :
        ∑ c ∈ C, (vertexSetDist G c T : ℝ) + ∑ t ∈ T, (vertexSetDist G t C : ℝ) = 0 :=
      h0.resolve_right hden.ne'
    have hCnonneg : 0 ≤ ∑ c ∈ C, (vertexSetDist G c T : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hTnonneg : 0 ≤ ∑ t ∈ T, (vertexSetDist G t C : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hCsum : ∑ c ∈ C, (vertexSetDist G c T : ℝ) = 0 := by linarith
    have hTsum : ∑ t ∈ T, (vertexSetDist G t C : ℝ) = 0 := by linarith
    have hCsub : C ⊆ T := by
      intro c hc
      have hcz : (vertexSetDist G c T : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.cast_nonneg _).mp hCsum c hc
      exact (vertexSetDist_eq_zero_iff hconn c hT).mp (Nat.cast_eq_zero.mp hcz)
    have hTsub : T ⊆ C := by
      intro t ht
      have htz : (vertexSetDist G t C : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.cast_nonneg _).mp hTsum t ht
      exact (vertexSetDist_eq_zero_iff hconn t hC).mp (Nat.cast_eq_zero.mp htz)
    exact Finset.Subset.antisymm hCsub hTsub
  · rintro rfl
    exact closestProximity_self G C

/-- On a connected graph, the closest network proximity between two nonempty finite vertex sets
`C` and `T` is strictly positive if and only if `C ≠ T`. -/
theorem closestProximity_pos_iff {G : SimpleGraph V} (hconn : G.Connected)
    {C T : Finset V} (hC : C.Nonempty) (hT : T.Nonempty) :
    0 < closestProximity G C T ↔ C ≠ T := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp [closestProximity_nonneg G C T, closestProximity_eq_zero_iff hconn hC hT]

/-- When `G` has finite diameter (`G.ediam ≠ ⊤`), closest network proximity is at most `G.diam`. -/
theorem closestProximity_le_diam_of_ediam_ne_top {G : SimpleGraph V} (hfin : G.ediam ≠ ⊤)
    (C T : Finset V) :
    closestProximity G C T ≤ G.diam := by
  unfold closestProximity
  have hden_nonneg : 0 ≤ (C.card : ℝ) + (T.card : ℝ) := by positivity
  rcases hden_nonneg.eq_or_lt with hden0 | hden_pos
  · rw [← hden0, div_zero]
    exact Nat.cast_nonneg _
  · rw [div_le_iff₀ hden_pos]
    have hC : ∑ c ∈ C, (vertexSetDist G c T : ℝ) ≤ (C.card : ℝ) * (G.diam : ℝ) := by
      calc
        ∑ c ∈ C, (vertexSetDist G c T : ℝ)
            ≤ ∑ _c ∈ C, (G.diam : ℝ) :=
          Finset.sum_le_sum fun c _ => Nat.cast_le.mpr (vertexSetDist_le_diam hfin c T)
        _ = (C.card : ℝ) * (G.diam : ℝ) := by simp
    have hT : ∑ t ∈ T, (vertexSetDist G t C : ℝ) ≤ (T.card : ℝ) * (G.diam : ℝ) := by
      calc
        ∑ t ∈ T, (vertexSetDist G t C : ℝ)
            ≤ ∑ _t ∈ T, (G.diam : ℝ) :=
          Finset.sum_le_sum fun t _ => Nat.cast_le.mpr (vertexSetDist_le_diam hfin t C)
        _ = (T.card : ℝ) * (G.diam : ℝ) := by simp
    linarith

/-- On a finite connected graph, closest network proximity is at most the graph diameter
`G.diam`. -/
theorem closestProximity_le_diam [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (C T : Finset V) :
    closestProximity G C T ≤ G.diam := by
  have : Nonempty V := hconn.nonempty
  exact closestProximity_le_diam_of_ediam_ne_top (G.connected_iff_ediam_ne_top.mp hconn) C T

/-- Closest network proximity is invariant under graph isomorphism. -/
theorem closestProximity_map_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (C T : Finset V) :
    closestProximity H (C.map e.toEquiv.toEmbedding) (T.map e.toEquiv.toEmbedding) =
      closestProximity G C T := by
  simp only [closestProximity, Finset.sum_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
    Finset.card_map, vertexSetDist_map_iso]

section DegreeMatchedNull

/-- Two finite vertex sets `S` and `S'` in `G` have matching degree multisets when the multisets
of vertex degrees in `S` and `S'` coincide. This is an exact specialization of Zhou et al.'s
"similar degree distributions" condition. -/
def HasSameDegreeMultiset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (S S' : Finset V) : Prop :=
  S'.val.map (fun v => G.degree v) = S.val.map (fun v => G.degree v)

theorem HasSameDegreeMultiset.refl (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (S : Finset V) : HasSameDegreeMultiset G S S :=
  rfl

theorem HasSameDegreeMultiset.symm {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {S S' : Finset V} (h : HasSameDegreeMultiset G S S') : HasSameDegreeMultiset G S' S :=
  Eq.symm h

theorem HasSameDegreeMultiset.trans {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {S₁ S₂ S₃ : Finset V} (h₁ : HasSameDegreeMultiset G S₁ S₂)
    (h₂ : HasSameDegreeMultiset G S₂ S₃) : HasSameDegreeMultiset G S₁ S₃ :=
  Eq.trans h₂ h₁

theorem HasSameDegreeMultiset.card_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {S S' : Finset V} (h : HasSameDegreeMultiset G S S') : S'.card = S.card := by
  have hc := congrArg Multiset.card h
  simpa only [Multiset.card_map, Finset.card_def] using hc

theorem HasSameDegreeMultiset.nonempty {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {S S' : Finset V} (h : HasSameDegreeMultiset G S S') (hS : S.Nonempty) : S'.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hc := h.card_eq
  rw [hemp, Finset.card_empty] at hc
  exact hS.card_pos.ne hc

/-- Any vertex set with the same degree multiset as `Finset.univ` must equal `Finset.univ`. -/
theorem HasSameDegreeMultiset.eq_univ_of_eq_univ {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {S' : Finset V} (h : HasSameDegreeMultiset G Finset.univ S') :
    S' = Finset.univ :=
  Finset.eq_univ_of_card S' (by simpa using h.card_eq)

/-- A family of `B` reference pairs `(C_b, T_b)` is an exact degree-matched sample for `(C, T)`
when every `C_b` has the same degree multiset as `C` and every `T_b` has the same degree multiset
as `T`. -/
def IsDegreeMatchedSample (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (C T : Finset V) {B : ℕ} (draws : Fin B → Finset V × Finset V) : Prop :=
  ∀ b, HasSameDegreeMultiset G C (draws b).1 ∧ HasSameDegreeMultiset G T (draws b).2

theorem isDegreeMatchedSample_swap (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (C T : Finset V) {B : ℕ} (draws : Fin B → Finset V × Finset V) :
    IsDegreeMatchedSample G T C (fun b => ((draws b).2, (draws b).1)) ↔
      IsDegreeMatchedSample G C T draws := by
  simp only [IsDegreeMatchedSample, and_comm]

end DegreeMatchedNull

/-- Empirical mean `d̄_r` of closest network proximity across `B` reference pairs. -/
noncomputable def nullProximityMean (G : SimpleGraph V) {B : ℕ}
    (draws : Fin B → Finset V × Finset V) : ℝ :=
  (∑ b : Fin B, closestProximity G (draws b).1 (draws b).2) / (B : ℝ)

/-- `nullProximityMean` equals Mathlib's uniform average `Finset.expect` over `Fin B`. -/
theorem nullProximityMean_eq_expect (G : SimpleGraph V) {B : ℕ}
    (draws : Fin B → Finset V × Finset V) :
    nullProximityMean G draws =
      Finset.univ.expect (fun b : Fin B => closestProximity G (draws b).1 (draws b).2) := by
  rw [nullProximityMean, Finset.expect_eq_sum_div_card]
  simp

/-- Empirical (population `1 / B`) standard deviation `σ_r` of closest network proximity across
`B` reference pairs. -/
noncomputable def nullProximityStd (G : SimpleGraph V) {B : ℕ}
    (draws : Fin B → Finset V × Finset V) : ℝ :=
  Real.sqrt
    ((∑ b : Fin B,
        (closestProximity G (draws b).1 (draws b).2 - nullProximityMean G draws) ^ 2) / (B : ℝ))

theorem nullProximityMean_nonneg (G : SimpleGraph V) {B : ℕ}
    (draws : Fin B → Finset V × Finset V) :
    0 ≤ nullProximityMean G draws := by
  unfold nullProximityMean
  exact div_nonneg (Finset.sum_nonneg fun _ _ => closestProximity_nonneg G _ _) (Nat.cast_nonneg _)

/-- On a finite connected graph, the null proximity mean is at most the graph diameter. -/
theorem nullProximityMean_le_diam [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {B : ℕ} (draws : Fin B → Finset V × Finset V) :
    nullProximityMean G draws ≤ G.diam := by
  unfold nullProximityMean
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  · have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    rw [div_le_iff₀ hBpos]
    calc
      ∑ b : Fin B, closestProximity G (draws b).1 (draws b).2
          ≤ ∑ _b : Fin B, (G.diam : ℝ) :=
        Finset.sum_le_sum fun b _ => closestProximity_le_diam hconn (draws b).1 (draws b).2
      _ = (G.diam : ℝ) * (B : ℝ) := by simp [mul_comm]

theorem nullProximityStd_nonneg (G : SimpleGraph V) {B : ℕ}
    (draws : Fin B → Finset V × Finset V) :
    0 ≤ nullProximityStd G draws :=
  Real.sqrt_nonneg _

theorem nullProximityMean_swap (G : SimpleGraph V) {B : ℕ}
    (draws : Fin B → Finset V × Finset V) :
    nullProximityMean G (fun b => ((draws b).2, (draws b).1)) = nullProximityMean G draws := by
  simp only [nullProximityMean, closestProximity_comm]

theorem nullProximityStd_swap (G : SimpleGraph V) {B : ℕ}
    (draws : Fin B → Finset V × Finset V) :
    nullProximityStd G (fun b => ((draws b).2, (draws b).1)) = nullProximityStd G draws := by
  simp only [nullProximityStd, nullProximityMean_swap, closestProximity_comm]

/-- For a nonempty sample (`0 < B`), the null standard deviation `σ_r` vanishes if and only if
every reference draw achieves the same closest network proximity. -/
theorem nullProximityStd_eq_zero_iff (G : SimpleGraph V) {B : ℕ} (hB : 0 < B)
    (draws : Fin B → Finset V × Finset V) :
    nullProximityStd G draws = 0 ↔
      ∀ b₁ b₂ : Fin B,
        closestProximity G (draws b₁).1 (draws b₁).2 =
          closestProximity G (draws b₂).1 (draws b₂).2 := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hvar_nonneg :
      0 ≤ (∑ b : Fin B,
        (closestProximity G (draws b).1 (draws b).2 - nullProximityMean G draws) ^ 2) / (B : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hBpos.le
  rw [nullProximityStd, Real.sqrt_eq_zero hvar_nonneg, div_eq_zero_iff]
  constructor
  · intro h
    have hsum :
        ∑ b : Fin B,
          (closestProximity G (draws b).1 (draws b).2 - nullProximityMean G draws) ^ 2 = 0 :=
      h.resolve_right hBpos.ne'
    have hall : ∀ b : Fin B,
        closestProximity G (draws b).1 (draws b).2 = nullProximityMean G draws := by
      intro b
      have hb :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum b (Finset.mem_univ b)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hb)
    intro b₁ b₂
    rw [hall b₁, hall b₂]
  · intro hconst
    left
    have hmean : ∀ b : Fin B,
        nullProximityMean G draws = closestProximity G (draws b).1 (draws b).2 := by
      intro b
      unfold nullProximityMean
      have hsum :
          ∑ b' : Fin B, closestProximity G (draws b').1 (draws b').2 =
            (B : ℝ) * closestProximity G (draws b).1 (draws b).2 := by
        calc
          ∑ b' : Fin B, closestProximity G (draws b').1 (draws b').2
              = ∑ _b' : Fin B, closestProximity G (draws b).1 (draws b).2 :=
            Finset.sum_congr rfl fun b' _ => hconst b' b
          _ = (B : ℝ) * closestProximity G (draws b).1 (draws b).2 := by simp
      rw [hsum, mul_div_cancel_left₀ _ hBpos.ne']
    exact Finset.sum_eq_zero fun b _ => by rw [hmean b, sub_self, zero_pow two_ne_zero]

/-- **Proximity z-score** `Z_{d_{CT}} = (⟨d_{CT}⟩ - d̄_r) / σ_r` relative to a reference sample
`draws`, defined (`some`) precisely when `σ_r > 0` and `none` when the reference proximities have
zero dispersion. This raw arithmetic helper does not enforce degree matching; see `IsProximal` for
the degree-matched classification predicate.

Source: Zhou et al., *Cell Discovery* 6 (2020), 14, Eq. (2). -/
noncomputable def proximityZScore (G : SimpleGraph V) (C T : Finset V) {B : ℕ}
    (draws : Fin B → Finset V × Finset V) : Option ℝ :=
  let σ := nullProximityStd G draws
  if 0 < σ then
    some ((closestProximity G C T - nullProximityMean G draws) / σ)
  else
    none

theorem isSome_proximityZScore_iff (G : SimpleGraph V) (C T : Finset V) {B : ℕ}
    (draws : Fin B → Finset V × Finset V) :
    (proximityZScore G C T draws).isSome ↔ 0 < nullProximityStd G draws := by
  dsimp only [proximityZScore]
  split_ifs with h <;> simp [h]

theorem proximityZScore_eq_none_iff (G : SimpleGraph V) (C T : Finset V) {B : ℕ}
    (draws : Fin B → Finset V × Finset V) :
    proximityZScore G C T draws = none ↔ nullProximityStd G draws = 0 := by
  have hnn : 0 ≤ nullProximityStd G draws := nullProximityStd_nonneg G draws
  dsimp only [proximityZScore]
  split_ifs with h
  · simp [h.ne']
  · exact ⟨fun _ => le_antisymm (not_lt.mp h) hnn, fun _ => rfl⟩

theorem proximityZScore_swap (G : SimpleGraph V) (C T : Finset V) {B : ℕ}
    (draws : Fin B → Finset V × Finset V) :
    proximityZScore G T C (fun b => ((draws b).2, (draws b).1)) =
      proximityZScore G C T draws := by
  simp only [proximityZScore, nullProximityStd_swap, nullProximityMean_swap, closestProximity_comm]

/-- When `C` and `T` are both the entire vertex set `Finset.univ`, every degree-matched draw must
also return `(Finset.univ, Finset.univ)`, so every reference proximity is `0`, `σ_r = 0`, and no
z-score is computed (`proximityZScore = none`). -/
theorem proximityZScore_univ_eq_none [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : ℕ} {draws : Fin B → Finset V × Finset V}
    (hmatch : IsDegreeMatchedSample G Finset.univ Finset.univ draws) :
    nullProximityMean G draws = 0 ∧
      nullProximityStd G draws = 0 ∧
      proximityZScore G Finset.univ Finset.univ draws = none := by
  have hdraw (b : Fin B) : closestProximity G (draws b).1 (draws b).2 = 0 := by
    have h1 := (hmatch b).1.eq_univ_of_eq_univ
    have h2 := (hmatch b).2.eq_univ_of_eq_univ
    rw [h1, h2, closestProximity_self]
  have hmean : nullProximityMean G draws = 0 := by
    simp [nullProximityMean, hdraw]
  have hstd : nullProximityStd G draws = 0 := by
    simp [nullProximityStd, hmean, hdraw]
  exact ⟨hmean, hstd, (proximityZScore_eq_none_iff G Finset.univ Finset.univ draws).mpr hstd⟩

/-- Descriptive lower-tail fraction: the proportion of the `B` reference draws whose closest
network proximity is at most the observed proximity `⟨d_{CT}⟩`, counting ties with `≤` and
without a `(k + 1) / (B + 1)` adjustment. -/
noncomputable def empiricalLowerTailFraction (G : SimpleGraph V) (C T : Finset V) {B : ℕ}
    (draws : Fin B → Finset V × Finset V) : ℝ :=
  ((Finset.univ.filter fun b : Fin B =>
      closestProximity G (draws b).1 (draws b).2 ≤ closestProximity G C T).card : ℝ) / (B : ℝ)

theorem empiricalLowerTailFraction_nonneg (G : SimpleGraph V) (C T : Finset V) {B : ℕ}
    (draws : Fin B → Finset V × Finset V) :
    0 ≤ empiricalLowerTailFraction G C T draws := by
  unfold empiricalLowerTailFraction
  positivity

theorem empiricalLowerTailFraction_le_one (G : SimpleGraph V) (C T : Finset V) {B : ℕ}
    (draws : Fin B → Finset V × Finset V) :
    empiricalLowerTailFraction G C T draws ≤ 1 := by
  unfold empiricalLowerTailFraction
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  · have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    rw [div_le_one hBpos]
    have hle :
        (Finset.univ.filter fun b : Fin B =>
          closestProximity G (draws b).1 (draws b).2 ≤ closestProximity G C T).card ≤ B := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin B))
        (fun b => closestProximity G (draws b).1 (draws b).2 ≤ closestProximity G C T)
    exact_mod_cast hle

theorem empiricalLowerTailFraction_swap (G : SimpleGraph V) (C T : Finset V) {B : ℕ}
    (draws : Fin B → Finset V × Finset V) :
    empiricalLowerTailFraction G T C (fun b => ((draws b).2, (draws b).1)) =
      empiricalLowerTailFraction G C T draws := by
  simp only [empiricalLowerTailFraction, closestProximity_comm]

/-- Degree-matched threshold classification rule for closest network proximity: `draws` is an
exact degree-matched sample for `(C, T)`, the proximity z-score is defined and strictly below
`zThresh` (default `-1.5`), and `empiricalLowerTailFraction` is strictly below `pThresh` (default
`0.05`). This is a deterministic threshold predicate on the given sample rather than a calibrated
statistical significance test under a sampling law.

Source: Zhou et al., *Cell Discovery* 6 (2020), 14, Methods, "Network proximity measure". -/
def IsProximal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C T : Finset V) {B : ℕ} (draws : Fin B → Finset V × Finset V)
    (zThresh : ℝ := -3 / 2) (pThresh : ℝ := 1 / 20) : Prop :=
  IsDegreeMatchedSample G C T draws ∧
    ∃ z, proximityZScore G C T draws = some z ∧ z < zThresh ∧
      empiricalLowerTailFraction G C T draws < pThresh

theorem isProximal_swap [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C T : Finset V) {B : ℕ} (draws : Fin B → Finset V × Finset V) (zThresh pThresh : ℝ) :
    IsProximal G T C (fun b => ((draws b).2, (draws b).1)) zThresh pThresh ↔
      IsProximal G C T draws zThresh pThresh := by
  simp only [IsProximal, isDegreeMatchedSample_swap, proximityZScore_swap,
    empiricalLowerTailFraction_swap]

/-- Full-graph sets `C = T = univ` never satisfy `IsProximal` for any reference sample `draws`:
unmatched samples fail the degree-matching condition, and every degree-matched sample has zero
dispersion and hence an undefined z-score. -/
theorem not_isProximal_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : ℕ} (draws : Fin B → Finset V × Finset V) (zThresh pThresh : ℝ) :
    ¬ IsProximal G Finset.univ Finset.univ draws zThresh pThresh := by
  rintro ⟨hmatch, z, hz, _, _⟩
  have hnone := (proximityZScore_univ_eq_none hmatch).2.2
  rw [hnone] at hz
  simp at hz

end SimpleGraph.NetworkProximity
