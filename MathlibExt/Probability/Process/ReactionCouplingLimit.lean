/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionLocalization
public import MathlibExt.Probability.Process.ReactionMatchedGrid
public import MathlibExt.Probability.Process.ReactionCouplingVersions

/-! # Almost-sure prefix comparison on a fixed split sample -/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal Topology

namespace WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory.ReactionTimeChange

open ProbabilityTheory ReactionGrid

-- The reconstructed local paths eventually match on each compact horizon. With a geometrically
-- decreasing bound on the mesh, the single split sample and all its auxiliary samples work
-- simultaneously on every bounded prefix. For each sample the finite lattice range allows a local
-- rate envelope; no deterministic bound on the original rates is imposed.
--
-- Source: derived here by countable Borel–Cantelli, compact localization, and the matched prefix.
theorem IsSplitCoupling.ae_eventually_matched_prefix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d R : ℕ} {I : Ω → Fin d → ℤ}
    {ζ : Fin R → Fin d → ℤ} {r r' : Fin R → (Fin d → ℝ) → ℝ≥0} {X Z : Ω → ReactionPath d}
    {N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ} (h : IsSplitCoupling d R P I ζ r r' X Z N)
    (hn : ∀ i t, Measurable (N i t)) (hr : ∀ k, Measurable (r k)) (hr' : ∀ k, Measurable (r' k))
    (s : ℕ → ℕ → ℝ≥0) (hs : ∀ n, IsPartition (s n))
    (hδ : ∀ n, partitionMesh (s n) ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
    let Q := P.prod (Measure.infinitePi (fun _ : ℕ ↦ P))
    let data (n : ℕ) (p : Ω × (ℕ → Ω)) : LocalDriverData d R :=
      (I p.1, fun m ↦ commonBlocksAlongSplit N I X Z r r' (s n) (hs n) m p)
    ∀ᵐ p ∂Q, ∀ T : ℝ≥0, ∀ᶠ n in atTop, ∃ K, T ≤ s n K ∧
      MatchedStepPrefix (s n) K (X p.1).toFun (fun t ↦ decodeLocalEval r ζ (hs n) t (data n p)) ∧
      MatchedStepPrefix (s n) K (Z p.1).toFun
        (fun t ↦ decodeLocalEval r' ζ (hs n) t (data n p)) := by
  intro Q data
  let Q' := Measure.infinitePi (fun _ : ℕ ↦ P)
  have hfst := (measurePreserving_fst (μ := P) (ν := Q')).quasiMeasurePreserving
  have hsnd := (measurePreserving_snd (μ := P) (ν := Q')).quasiMeasurePreserving
  have hgood : ∀ᵐ ω ∂P, GoodCountFamily (fun i t ↦ N i t ω) := by
    apply ae_all_iff.mpr
    intro i
    have hN := h.2.2.2.1
    filter_upwards [(hN.1 i).ae_monotone, hN.2.1 i, (hN.1 i).ae_zero] with ω hm hc hz
    exact ⟨hm, hc.isRightContinuous, hz⟩
  have hPad : ∀ᵐ p ∂Q, ∀ m, GoodCountFamily (fun i t ↦ N i t (p.2 m)) := by
    apply ae_all_iff.mpr
    intro m
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) m).quasiMeasurePreserving.comp
      hsnd).ae hgood
  filter_upwards [hfst.ae hgood, hPad, hfst.ae h.ae_lattice_values,
    hfst.ae (h.ae_jointTimeChange hr hr'), h.ae_eventually_all_good hn hr hr' s hs hδ]
    with p hN hPad hLat hTC hAll
  intro T
  obtain ⟨H, hH⟩ := exists_nat_ge T
  obtain ⟨M, hM⟩ := exists_commonNeighbourBound_on_Icc (X p.1) (Z p.1) hLat.1 hLat.2 r r' ζ H
  refine (hAll H M).mono fun n hGood ↦ ?_
  let K := partitionPrefixIndex (hs n) (H : ℝ≥0)
  refine ⟨K, hH.trans (lt_partitionPrefixIndex_time (hs n) H).le, ?_⟩
  apply matches_commonBlocks_of_good_prefix N I X Z r r' ζ (s n) (hs n) K M p
    hN hPad hLat.1 hLat.2
  · intro U i
    simpa only [jointSplitRate, jointLeft_jointState, jointRight_jointState] using hTC.2.1 U i
  · intro t
    simpa only [Function.comp_def, jointSplitRate, jointLeft_jointState, jointRight_jointState]
      using hTC.2.2 t
  · intro m hm
    exact hM (s n m) (partition_time_le_of_lt_prefixIndex (hs n) H hm)
  · exact hGood

end WantedExt.Biology.LocalCommonReactionPathWanted

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory ReactionGrid

-- Bounded whole-path tests converge along geometrically bounded meshes. The same split sample is
-- used for all partitions. On that space the decoded local tests have the original local test law
-- and converge pointwise by separately retiming the two paths.
--
-- Source: derived here by the matched-prefix construction and dominated convergence.
theorem localCRP_tests_tendsto_of_geometric_mesh
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {d R : ℕ} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {μ₀ : Measure (Fin d → ℤ)} {I : Ω → Fin d → ℤ} {I' : Ω' → Fin d → ℤ}
    (hI : HasLaw I μ₀ P) (hI' : HasLaw I' μ₀ P') (ζ : Fin R → Fin d → ℤ)
    (r r' : Fin R → (Fin d → ℝ) → ℝ≥0) (hr : ∀ k, Measurable (r k))
    (hr' : ∀ k, Measurable (r' k)) (s : ℕ → ℕ → ℝ≥0) (hs : ∀ n, IsPartition (s n))
    (hδ : ∀ n, partitionMesh (s n) ≤ (2⁻¹ : ℝ≥0∞) ^ n)
    {X Z : Ω → ReactionPath d} {X' Z' : ℕ → Ω' → ReactionPath d}
    {N : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ} {N' : ℕ → Fin R × ℕ → ℝ≥0 → Ω' → ℕ}
    (hsc : IsSplitCoupling d R P I ζ r r' X Z N)
    (hloc : ∀ n, IsLocalCRPCoupling d R P' I' ζ r r' (s n) (X' n) (Z' n) (N' n))
    (hn : ∀ i t, Measurable (N i t)) (hn' : ∀ n i t, Measurable (N' n i t))
    {f : ReactionPath d × ReactionPath d → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ p, |f p| ≤ C) :
    Tendsto (fun n ↦ ∫ ω, f (X' n ω, Z' n ω) ∂P') atTop
      (𝓝 (∫ ω, f (X ω, Z ω) ∂P)) := by
  let noise := Measure.infinitePi (fun _ : ℕ ↦ P)
  let Q := P.prod noise
  let Sample := Ω × (ℕ → Ω)
  let p := measurePreserving_fst (μ := P) (ν := noise)
  let data (n : ℕ) (w : Sample) : LocalDriverData d R :=
    (I w.1, fun j ↦ commonBlocksAlongSplit N I X Z r r' (s n) (hs n) j w)
  let ν (k : Fin R) := P.map (fun ω t ↦ N (0, k) t ω)
  let (k : Fin R) : IsProbabilityMeasure (ν k) :=
    inferInstanceAs (IsProbabilityMeasure (P.map (fun ω t ↦ N (0, k) t ω)))
  let μ := μ₀.prod (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν)
  have hData (n : ℕ) : HasLaw (data n) μ Q :=
    hsc.hasLaw_commonBlocksAlongSplit hn hr hr' hI (s n) (hs n)
  have hMarg (n : ℕ) (k : Fin R) (m : ℕ) : HasLaw (fun ω t ↦ N' n (k, m) t ω) (ν k) P' := by
    have he := (hsc.2.2.2.1.1 (0, k)).identDistrib_count_path
      ((hloc n).2.2.2.1.1 (k, m)) (hn (0, k)) (hn' n (k, m))
    exact he.hasLaw (hasLaw_map ((Measurable.of_eval (hn (0, k))).aemeasurable))
  have hOrig (n : ℕ) : HasLaw (fun ω ↦ (I' ω, fun m k t ↦ N' n (k, m) t ω)) μ P' :=
    (hloc n).hasLaw_inputData hI' (hn' n) ν (hMarg n)
  let G (n : ℕ) (w : Sample) := decodedLocalTest r r' ζ (hs n) f (data n w)
  have hG (n : ℕ) : AEMeasurable (G n) Q :=
    (measurable_decodedLocalTest r r' ζ (hs n) hf).comp_aemeasurable (hData n).aemeasurable
  have htest (n : ℕ) : (∫ ω, f (X' n ω, Z' n ω) ∂P') = ∫ w, G n w ∂Q :=
    (hloc n).integral_decodedLocalTest_of_same_input (hs n)
      ((hOrig n).identDistrib (hData n)) hf
  let g (n k : ℕ) (w : Sample) := f (decodedLocalGrid r ζ (hs n) k (data n w),
    decodedLocalGrid r' ζ (hs n) k (data n w))
  have hGrid (n : ℕ) : ∀ᵐ w ∂Q, Tendsto (fun k ↦ g n k w) atTop (𝓝 (G n w)) :=
    (hloc n).ae_tendsto_decodedLocalGridTest_of_same_input (hs n) (hOrig n) (hData n) hf
  have hBound (n : ℕ) : ∀ᵐ w ∂Q, ‖G n w‖ ≤ C := by
    filter_upwards [hGrid n] with w hw
    rw [Real.norm_eq_abs]
    exact le_of_tendsto ((continuous_abs.tendsto (G n w)).comp hw)
      (Eventually.of_forall fun k ↦ hC _)
  let δ (n : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ n
  have hδcoe (n : ℕ) : (δ n : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) ^ n := by norm_num [δ, ENNReal.coe_inv]
  have hδ₀ : Tendsto (fun n ↦ (δ n : ℝ)) atTop (𝓝 0) := by
    have he : (fun n ↦ (δ n : ℝ)) = fun n ↦ (2⁻¹ : ℝ) ^ n := by
      funext n
      norm_num [δ, NNReal.coe_inv]
    rw [he]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hwidth (n m : ℕ) : s n (m + 1) - s n m ≤ δ n := by
    apply partition_width_le_of_mesh_le
    rw [hδcoe]
    exact hδ n
  have hlim : ∀ᵐ w ∂Q, Tendsto (fun n ↦ G n w) atTop (𝓝 (f (X w.1, Z w.1))) := by
    filter_upwards [ae_all_iff.mpr hGrid, p.quasiMeasurePreserving.ae hsc.ae_lattice_values,
      hsc.ae_eventually_matched_prefix hn hr hr' s hs hδ] with w hGrid hLat hmatch
    have hselect (n : ℕ) : ∃ k : ℕ, n ≤ k ∧ dist (g n k w) (G n w) < (gridDelay n : ℝ) := by
      exact ((eventually_ge_atTop n).and
        ((Metric.tendsto_nhds.mp (hGrid n)) _ (NNReal.coe_pos.mpr (gridDelay_pos n)))).exists
    choose k hkn he using hselect
    have hk : Tendsto k atTop atTop := tendsto_atTop.mpr fun i ↦
      (eventually_ge_atTop i).mono fun n hn ↦ hn.trans (hkn n)
    have hx := j1Converges_matched_prefix_grids (X w.1) hLat.1
      (fun n t ↦ decodeLocalEval r ζ (hs n) t (data n w)) s hs δ hδ₀ hwidth k hk
      (fun T ↦ (hmatch T).mono fun _ ⟨K, hK, h⟩ ↦ ⟨K, hK, h.1⟩)
    have hz := j1Converges_matched_prefix_grids (Z w.1) hLat.2
      (fun n t ↦ decodeLocalEval r' ζ (hs n) t (data n w)) s hs δ hδ₀ hwidth k hk
      (fun T ↦ (hmatch T).mono fun _ ⟨K, hK, h⟩ ↦ ⟨K, hK, h.2⟩)
    have hg : Tendsto (fun n ↦ g n (k n) w) atTop (𝓝 (f (X w.1, Z w.1))) :=
      (hf.tendsto _).comp (tendsto_pair_of_j1 hx hz)
    have hd : Tendsto (fun n ↦ g n (k n) w - G n w) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [tendsto_gridDelay.eventually (eventually_lt_nhds hε)] with n hn
      simpa only [Real.dist_eq, sub_zero] using (he n).trans hn
    simpa only [sub_sub_cancel, sub_zero] using hg.sub hd
  have hIntegral := tendsto_integral_of_dominated_convergence (fun _ : Sample ↦ C)
    (fun n ↦ (hG n).aestronglyMeasurable) (integrable_const _) hBound hlim
  have hTarget : (∫ w : Sample, f (X w.1, Z w.1) ∂Q) = ∫ ω, f (X ω, Z ω) ∂P :=
    p.hasLaw.integral_comp (hsc.aemeasurable_test hf).aestronglyMeasurable
  rw [hTarget] at hIntegral
  exact hIntegral.congr (fun n ↦ (htest n).symm)

end ProbabilityTheory.ReactionTimeChange
