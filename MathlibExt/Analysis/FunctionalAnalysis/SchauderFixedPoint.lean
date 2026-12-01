/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Data.Set.Finite.Basic
import MathlibExt.Topology.FixedPoint.BrouwerConvex

@[expose] public section

open Set
open Filter Topology

namespace MathlibExt.Analysis.FunctionalAnalysis.GeometricWanted

section Net

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set E}

omit [NormedSpace ℝ E] in
/-- Finite `δ`-net in `K` covering `K` (Schauder step B1). -/
private theorem schauderNet (hK_nonempty : K.Nonempty) (hK_compact : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (y : Fin m → E),
      0 < m ∧ (∀ i, y i ∈ K) ∧ K ⊆ ⋃ i, Metric.ball (y i) δ := by
  obtain ⟨t, hts, hfin, hcover⟩ := finite_cover_balls_of_compact hK_compact hδ
  obtain ⟨x0, hx0⟩ := hK_nonempty
  obtain ⟨z, hz, -⟩ := Set.mem_iUnion₂.mp (hcover hx0)
  have hSne : hfin.toFinset.Nonempty := ⟨z, (Set.Finite.mem_toFinset hfin).mpr hz⟩
  refine ⟨hfin.toFinset.card,
    fun i => (((hfin.toFinset.equivFin.symm i : ↥hfin.toFinset)) : E),
    Finset.card_pos.mpr hSne, ?_, ?_⟩
  · intro i
    exact hts ((Set.Finite.mem_toFinset hfin).mp (hfin.toFinset.equivFin.symm i).property)
  · intro x hx
    obtain ⟨w, hw, hwx⟩ := Set.mem_iUnion₂.mp (hcover hx)
    have hwS : w ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr hw
    refine Set.mem_iUnion.mpr ⟨hfin.toFinset.equivFin ⟨w, hwS⟩, ?_⟩
    change x ∈ Metric.ball
      (((hfin.toFinset.equivFin.symm (hfin.toFinset.equivFin ⟨w, hwS⟩) :
        ↥hfin.toFinset)) : E) δ
    rw [Equiv.symm_apply_apply]
    exact hwx

end Net

section Weights

variable {E : Type*} [NormedAddCommGroup E]
variable {m : ℕ} (y : Fin m → E) (δ : ℝ)

/-- Partition-of-unity bump at `y i` (Schauder step B2). -/
private noncomputable def schauderPhi (i : Fin m) (x : E) : ℝ :=
  max 0 (δ - dist x (y i))

/-- Total weight (Schauder step B2). -/
private noncomputable def schauderSum (x : E) : ℝ :=
  ∑ i, schauderPhi y δ i x

/-- Normalized weight (Schauder step B2). -/
private noncomputable def schauderW (i : Fin m) (x : E) : ℝ :=
  schauderPhi y δ i x / schauderSum y δ x

private theorem schauderPhi_cont (i : Fin m) : Continuous (schauderPhi y δ i) := by
  change Continuous fun x => max 0 (δ - dist x (y i))
  fun_prop

private theorem schauderPhi_nonneg (i : Fin m) (x : E) :
    0 ≤ schauderPhi y δ i x :=
  le_max_left _ _

private theorem schauderPhi_pos (i : Fin m) (x : E) :
    0 < schauderPhi y δ i x ↔ dist x (y i) < δ := by
  change 0 < max 0 (δ - dist x (y i)) ↔ dist x (y i) < δ
  rw [lt_max_iff]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact sub_pos.mp h
  · intro h
    exact Or.inr (sub_pos.mpr h)

private theorem schauderSum_cont : Continuous (schauderSum y δ) :=
  continuous_finsetSum _ (fun i _ => schauderPhi_cont y δ i)

private theorem schauderSum_pos {K : Set E}
    (hcover : K ⊆ ⋃ i, Metric.ball (y i) δ) {x : E} (hx : x ∈ K) :
    0 < schauderSum y δ x := by
  obtain ⟨j, hjx⟩ := Set.mem_iUnion.mp (hcover hx)
  apply Finset.sum_pos' (fun i _ => schauderPhi_nonneg y δ i _)
  exact ⟨j, Finset.mem_univ j, (schauderPhi_pos y δ j x).mpr (Metric.mem_ball.mp hjx)⟩

private theorem schauderW_nonneg (i : Fin m) (x : E) :
    0 ≤ schauderW y δ i x :=
  div_nonneg (schauderPhi_nonneg y δ i x)
    (Finset.sum_nonneg (fun i _ => schauderPhi_nonneg y δ i x))

private theorem schauderW_sum {K : Set E}
    (hcover : K ⊆ ⋃ i, Metric.ball (y i) δ) {x : E} (hx : x ∈ K) :
    ∑ i, schauderW y δ i x = 1 := by
  have hsne : schauderSum y δ x ≠ 0 :=
    ne_of_gt (schauderSum_pos y δ hcover hx)
  have e : (∑ i, schauderPhi y δ i x) / schauderSum y δ x = 1 := div_self hsne
  rw [Finset.sum_div] at e
  exact e

private theorem schauderW_cont_on {K : Set E}
    (hcover : K ⊆ ⋃ i, Metric.ball (y i) δ) (i : Fin m) :
    ContinuousOn (schauderW y δ i) K := by
  apply ContinuousOn.div
  · exact (schauderPhi_cont y δ i).continuousOn
  · exact (schauderSum_cont y δ).continuousOn
  · intro x hx
    exact ne_of_gt (schauderSum_pos y δ hcover hx)

end Weights

section Simplex

/-- The standard simplex in `EuclideanSpace ℝ (Fin m)` (Schauder step B3). -/
private def schauderSimplex (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}

/-- Coordinate projections on Euclidean space are continuous. -/
private theorem schauderCoord_cont (m : ℕ) (i : Fin m) :
    Continuous (fun v : EuclideanSpace ℝ (Fin m) => v i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous

private theorem schauderSimplex_nonempty (m : ℕ) (hm : 0 < m) :
    (schauderSimplex m).Nonempty := by
  refine ⟨EuclideanSpace.single ⟨0, hm⟩ 1, ?_, ?_⟩
  · intro i
    have e : (EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) i
        = (if i = ⟨0, hm⟩ then (1 : ℝ) else 0) :=
      PiLp.single_apply 2 ℝ _ _ _
    rw [e]
    split_ifs <;> norm_num
  · have e : ∀ j : Fin m, (EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) j
        = (if j = ⟨0, hm⟩ then (1 : ℝ) else 0) :=
      fun j => PiLp.single_apply 2 ℝ _ _ _
    simp_rw [e, Finset.sum_ite_eq']
    simp

private theorem schauderSimplex_convex (m : ℕ) : Convex ℝ (schauderSimplex m) := by
  intro x hx y hy a b ha hb hab
  have hx' : (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := hx
  have hy' : (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 := hy
  change (∀ i, 0 ≤ (a • x + b • y) i) ∧ ∑ i, (a • x + b • y) i = 1
  constructor
  · intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx'.1 i)) (mul_nonneg hb (hy'.1 i))
  · simp_rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [hx'.2, hy'.2, mul_one, mul_one, hab]

private theorem schauderSimplex_closed (m : ℕ) : IsClosed (schauderSimplex m) := by
  have h1 : IsClosed {v : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ v i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (schauderCoord_cont m i)
  have h2 : IsClosed {v : EuclideanSpace ℝ (Fin m) | ∑ i, v i = 1} :=
    isClosed_eq (continuous_finsetSum _ (fun i _ => schauderCoord_cont m i))
      continuous_const
  exact h1.inter h2

private theorem schauderSimplex_isCompact (m : ℕ) :
    IsCompact (schauderSimplex m) := by
  refine Metric.isCompact_of_isClosed_isBounded (schauderSimplex_closed m) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun v hv => ?_⟩
  have hv' : (∀ i, 0 ≤ v.ofLp i) ∧ ∑ i, v.ofLp i = 1 := hv
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖v‖ ^ 2 ≤ 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i, ‖v.ofLp i‖ ^ 2 ≤ ∑ i, v.ofLp i := by
            apply Finset.sum_le_sum
            intro i _
            have h0 : 0 ≤ v.ofLp i := hv'.1 i
            have h1 : v.ofLp i ≤ 1 := by
              have hle :=
                Finset.single_le_sum (fun j _ => hv'.1 j) (Finset.mem_univ i)
              rwa [hv'.2] at hle
            rw [Real.norm_eq_abs, abs_of_nonneg h0]
            calc (v.ofLp i) ^ 2 = v.ofLp i * v.ofLp i := pow_two _
              _ ≤ v.ofLp i * 1 := mul_le_mul_of_nonneg_left h1 h0
              _ = v.ofLp i := mul_one _
        _ = 1 := hv'.2
  have habs : |‖v‖| ≤ 1 := abs_le_of_sq_le_sq (by simpa using hsq) zero_le_one
  rwa [abs_of_nonneg (norm_nonneg v)] at habs

end Simplex

section Center

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : ℕ} (y : Fin m → E)

/-- Barycenter map from the simplex (Schauder steps B3/B4). -/
private noncomputable def schauderCenter (v : EuclideanSpace ℝ (Fin m)) : E :=
  ∑ i, v i • y i

private theorem schauderCenter_cont : Continuous (schauderCenter y) := by
  change Continuous fun v : EuclideanSpace ℝ (Fin m) => ∑ i, v i • y i
  exact continuous_finsetSum _ (fun i _ => (schauderCoord_cont _ i).smul continuous_const)

private theorem schauderCenter_maps {K : Set E} (hK_convex : Convex ℝ K)
    (hymem : ∀ i, y i ∈ K) {v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ schauderSimplex m) : schauderCenter y v ∈ K := by
  have hv' : (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 := hv
  exact hK_convex.sum_mem (fun i _ => hv'.1 i) hv'.2 (fun i _ => hymem i)

end Center

section FiniteMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : ℕ} (y : Fin m → E) (δ : ℝ) (f : E → E)

/-- Finite-dimensional Schauder map on the simplex (Schauder step B4). -/
private noncomputable def schauderMap (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm
    (fun i => schauderW y δ i (f (schauderCenter y v)))

private theorem schauderMap_coord (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (schauderMap y δ f v) i = schauderW y δ i (f (schauderCenter y v)) := rfl

private theorem schauderMap_maps {K : Set E} (hK_convex : Convex ℝ K)
    (hymem : ∀ i, y i ∈ K) (hcover : K ⊆ ⋃ i, Metric.ball (y i) δ)
    (hf_maps : Set.MapsTo f K K) {v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ schauderSimplex m) : schauderMap y δ f v ∈ schauderSimplex m := by
  have hcvK : schauderCenter y v ∈ K :=
    schauderCenter_maps y hK_convex hymem hv
  have hfvK : f (schauderCenter y v) ∈ K := hf_maps hcvK
  change (∀ i, 0 ≤ (schauderMap y δ f v) i) ∧ ∑ i, (schauderMap y δ f v) i = 1
  constructor
  · intro i
    rw [schauderMap_coord]
    exact schauderW_nonneg y δ i _
  · simp_rw [schauderMap_coord]
    exact schauderW_sum y δ hcover hfvK

private theorem schauderMap_cont_on {K : Set E} (hK_convex : Convex ℝ K)
    (hymem : ∀ i, y i ∈ K) (hcover : K ⊆ ⋃ i, Metric.ball (y i) δ)
    (hf_cont : ContinuousOn f K) (hf_maps : Set.MapsTo f K K) :
    ContinuousOn (schauderMap y δ f) (schauderSimplex m) := by
  have hfc_on : ContinuousOn (fun v => f (schauderCenter y v)) (schauderSimplex m) :=
    hf_cont.comp (schauderCenter_cont y).continuousOn
      (fun v hv => schauderCenter_maps y hK_convex hymem hv)
  have hg_on :
      ContinuousOn (fun v (i : Fin m) => schauderW y δ i (f (schauderCenter y v)))
        (schauderSimplex m) := by
    refine continuousOn_pi.mpr fun i => ?_
    exact (schauderW_cont_on y δ hcover i).comp hfc_on
      (fun v hv => hf_maps (schauderCenter_maps y hK_convex hymem hv))
  exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp_continuousOn hg_on

end FiniteMap

section Approx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set E} {m : ℕ} (y : Fin m → E) (δ : ℝ) (f : E → E)

/-- Brouwer fixed point on the simplex with coordinates read off (Schauder step B4). -/
private theorem schauderFixedCoord (hK_convex : Convex ℝ K)
    (hymem : ∀ i, y i ∈ K) (hcover : K ⊆ ⋃ i, Metric.ball (y i) δ)
    (hf_cont : ContinuousOn f K) (hf_maps : Set.MapsTo f K K)
    (hm : 0 < m) :
    ∃ v ∈ schauderSimplex m,
      ∀ i, schauderW y δ i (f (schauderCenter y v)) = v i := by
  obtain ⟨v, hvS, hvv⟩ := MathlibExt.Topology.FixedPoint.brouwer_fixedPoint_of_isCompact_convex
    (schauderSimplex_nonempty m hm) (schauderSimplex_isCompact m)
    (schauderSimplex_convex m)
    (schauderMap_cont_on y δ f hK_convex hymem hcover hf_cont hf_maps)
    (fun v hv => schauderMap_maps y δ f hK_convex hymem hcover hf_maps hv)
  refine ⟨v, hvS, fun i => ?_⟩
  have e : (schauderMap y δ f v) i = v i :=
    congrArg (fun u : EuclideanSpace ℝ (Fin m) => u i) hvv
  rwa [schauderMap_coord] at e

/-- Approximate fixed point for every `δ > 0` (Schauder step B5). -/
private theorem schauderApprox (hK_convex : Convex ℝ K)
    (hymem : ∀ i, y i ∈ K) (hcover : K ⊆ ⋃ i, Metric.ball (y i) δ)
    (hf_maps : Set.MapsTo f K K)
    {v : EuclideanSpace ℝ (Fin m)} (hvS : v ∈ schauderSimplex m)
    (hcoord : ∀ i, schauderW y δ i (f (schauderCenter y v)) = v i) :
    ∃ x ∈ K, ‖f x - x‖ ≤ δ := by
  have hcenterK : schauderCenter y v ∈ K :=
    schauderCenter_maps y hK_convex hymem hvS
  have hfcenterK : f (schauderCenter y v) ∈ K := hf_maps hcenterK
  have hsumW : ∑ i, schauderW y δ i (f (schauderCenter y v)) = 1 :=
    schauderW_sum y δ hcover hfcenterK
  have hx_eq : schauderCenter y v
      = ∑ i, schauderW y δ i (f (schauderCenter y v)) • y i :=
    calc schauderCenter y v = ∑ i, v i • y i := rfl
      _ = ∑ i, schauderW y δ i (f (schauderCenter y v)) • y i :=
          Finset.sum_congr rfl (fun i _ => by rw [hcoord i])
  have hdecomp : schauderCenter y v - f (schauderCenter y v)
      = ∑ i, schauderW y δ i (f (schauderCenter y v))
        • (y i - f (schauderCenter y v)) := by
    have h1 : (∑ i, schauderW y δ i (f (schauderCenter y v))
          • (y i - f (schauderCenter y v)))
        = (∑ i, schauderW y δ i (f (schauderCenter y v)) • y i)
          - (∑ i, schauderW y δ i (f (schauderCenter y v)))
            • f (schauderCenter y v) := by
      rw [Finset.sum_smul]
      simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [h1]
    nth_rewrite 1 [hx_eq]
    rw [hsumW, one_smul]
  refine ⟨schauderCenter y v, hcenterK, ?_⟩
  rw [norm_sub_rev, hdecomp]
  calc ‖∑ i, schauderW y δ i (f (schauderCenter y v))
          • (y i - f (schauderCenter y v))‖
      ≤ ∑ i, ‖schauderW y δ i (f (schauderCenter y v))
          • (y i - f (schauderCenter y v))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i, schauderW y δ i (f (schauderCenter y v)) * δ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (schauderW_nonneg y δ i _)]
        by_cases hi : schauderW y δ i (f (schauderCenter y v)) = 0
        · rw [hi, zero_mul, zero_mul]
        · have hpos : 0 < schauderW y δ i (f (schauderCenter y v)) :=
            lt_of_le_of_ne' (schauderW_nonneg y δ i _) hi
          have hspos : 0 < schauderSum y δ (f (schauderCenter y v)) :=
            schauderSum_pos y δ hcover hfcenterK
          have hφ : 0 < schauderPhi y δ i (f (schauderCenter y v)) := by
            have e : schauderW y δ i (f (schauderCenter y v))
                  * schauderSum y δ (f (schauderCenter y v))
                = schauderPhi y δ i (f (schauderCenter y v)) := by
              change (schauderPhi y δ i _ / schauderSum y δ _)
                  * schauderSum y δ _ = _
              exact div_mul_cancel₀ _ (ne_of_gt hspos)
            rw [← e]
            exact mul_pos hpos hspos
          have hdist : dist (f (schauderCenter y v)) (y i) < δ :=
            (schauderPhi_pos y δ i _).mp hφ
          have hnorm : ‖y i - f (schauderCenter y v)‖ < δ := by
            rw [← dist_eq_norm, dist_comm]
            exact hdist
          exact mul_le_mul_of_nonneg_left hnorm.le (le_of_lt hpos)
    _ = δ := by
        rw [← Finset.sum_mul, hsumW, one_mul]

end Approx

section Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set E} {f : E → E}

omit [NormedSpace ℝ E] in
/-- Sequential limit of approximate fixed points (Schauder step B6). -/
private theorem schauderLimit (hK_compact : IsCompact K) (hf_cont : ContinuousOn f K)
    (happrox : ∀ k : ℕ, ∃ x ∈ K, ‖f x - x‖ ≤ 1 / ((k : ℝ) + 1)) :
    ∃ x ∈ K, f x = x := by
  choose x hxK hxe using happrox
  obtain ⟨a, haK, φ, hφmono, hφlim⟩ := hK_compact.tendsto_subseq (fun k => hxK k)
  have hfa : ContinuousWithinAt f K a := hf_cont.continuousWithinAt haK
  have hlimW : Tendsto (x ∘ φ) atTop (𝓝[K] a) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hφlim, Eventually.of_forall (fun k => hxK (φ k))⟩
  have hflim : Tendsto (f ∘ (x ∘ φ)) atTop (𝓝 (f a)) := hfa.tendsto.comp hlimW
  have hdiff : Tendsto (fun k => f ((x ∘ φ) k) - (x ∘ φ) k) atTop (𝓝 (f a - a)) :=
    hflim.sub hφlim
  have hzero : Tendsto (fun k => f ((x ∘ φ) k) - (x ∘ φ) k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => hxe (φ k)) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφmono.tendsto_atTop
  have heq : f a - a = 0 := tendsto_nhds_unique hdiff hzero
  exact ⟨a, haK, sub_eq_zero.mp heq⟩

end Limit

/--
Every continuous self-map of a nonempty compact convex subset of a real normed space has a fixed
point in that set. Source: J. Schauder, Studia Math. 2 (1930) 171-180; Leray-Schauder 1934 and
Schauder-Tychonoff extension; textbook Granas-Dugundji, 2003, I.4; Lean states nonempty compact
convex in real normed space with `ContinuousOn` and `MapsTo`.

Proves `Wanted` entry `schauder_fixedPoint`.
-/
theorem schauder_fixedPoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_nonempty : K.Nonempty) (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    {f : E → E} (hf_cont : ContinuousOn f K) (hf_maps : MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  apply schauderLimit hK_compact hf_cont
  intro k
  have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨m, y, hm, hymem, hcover⟩ := schauderNet hK_nonempty hK_compact hδ
  obtain ⟨v, hvS, hcoord⟩ := schauderFixedCoord y (1 / ((k : ℝ) + 1)) f hK_convex
    hymem hcover hf_cont hf_maps hm
  obtain ⟨x, hxK, hxe⟩ := schauderApprox y (1 / ((k : ℝ) + 1)) f hK_convex hymem
    hcover hf_maps hvS hcoord
  exact ⟨x, hxK, hxe⟩

end MathlibExt.Analysis.FunctionalAnalysis.GeometricWanted
