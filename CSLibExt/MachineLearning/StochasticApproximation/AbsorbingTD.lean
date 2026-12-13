/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.SurvivalSeries
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.EpisodeLayers
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.MarkedPrefix
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.ExitMass
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.ReachablePaths
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.StoppedCharge
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.TerminalMoment
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.CardinalLoss
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.EpisodeCharge
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.ChargeSeries
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.FreshEpisode
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.FrozenTableMoment
public import CSLibExt.MachineLearning.StochasticApproximation.Contraction
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.RescaledSynchronous
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.AccessibleStream
public import CSLibExt.MachineLearning.StochasticApproximation.NoiseAveraging

/-!
# Raw full-episode TD(0) for absorbing chains

Dayan-Sejnowski, TD(lambda) Converges with Probability 1 (1994), pp. 296-299:
equation (1) is the expected terminal return value, equation (2) is the
transient potential sum, equation (3) is the frozen full-episode update,
equation (5) is the one-hot mean-update equation in this setting, and
equation (6) is the learning-rate conditions. Tsitsiklis (1994) Theorem 3
is a proof ingredient only, cited at use sites.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD

variable (S T : Type*) [Fintype S] [Fintype T]

/-- The one-action MDP inherits substochastic rows from the genuine model. -/
theorem sspMDP_substochastic (C : ChainData S T)
    (h : IsAbsorbingModel S T C) : (sspMDP S T C).Substochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · cases a
    change 0 ≤ C.Q s s'
    exact h.Q_nonneg s s'
  · cases a
    change ∑ s', C.Q s s' ≤ 1
    have hU : 0 ≤ ∑ j, C.U s j := Finset.sum_nonneg fun j _ => h.U_nonneg s j
    have hrow := h.row_sum s
    linarith

/-- Normalization is derived from absorption, not assumed. -/
theorem episodeLaw_isProbability (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu) :
    IsProbabilityMeasure (episodeLaw S T C C.mu) := by
  classical
  have hpush : ∀ sk : Skel S T, Measurable (fun y : ℝ => (sk, y)) :=
    fun sk => measurable_const.prodMk measurable_id
  have hterm_mass : ∀ sk : Skel S T,
      (skelWeight S T C.Q C.U C.mu sk •
        Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2))
        Set.univ =
        skelWeight S T C.Q C.U C.mu sk := by
    intro sk
    have hmap : (Measure.map (fun y : ℝ => (sk, y))
        (C.rho sk.2.2)) Set.univ = 1 := by
      rw [MeasureTheory.Measure.map_apply (hpush sk)
        MeasurableSet.univ]
      simp only [Set.preimage_univ]
      have hprob := (h.rho_prob sk.2.2).measure_univ
      simpa using hprob
    simp [hmap, smul_eq_mul, mul_one]
  have htot : (episodeLaw S T C C.mu) Set.univ =
      ∑' sk : Skel S T, skelWeight S T C.Q C.U C.mu sk := by
    unfold episodeLaw
    rw [MeasureTheory.Measure.sum_apply _ MeasurableSet.univ]
    simp only [hterm_mass]
  have hlen : (∑' sk : Skel S T,
      skelWeight S T C.Q C.U C.mu sk) =
      ∑' k, PathEstimates.completedLayerMass S T C.Q C.U C.mu k :=
    PathEstimates.tsum_skelWeight_by_length S T C.Q C.U C.mu
  have hpart : ∀ N : ℕ, (∑ k ∈ Finset.range N,
      PathEstimates.completedLayerMass S T C.Q C.U C.mu k) =
      ENNReal.ofReal (1 - survivalProb S C.Q C.mu N) := by
    intro N
    have hpartial := PathEstimates.completedLayerMass_partial S T C.Q
      C.U C.mu h.Q_nonneg h.U_nonneg h.mu_nonneg
      h.row_sum N
    simpa [h.mu_sum] using hpartial
  have hsurv : Tendsto (survivalProb S C.Q C.mu) atTop
      (𝓝 0) :=
    habs
  have hreal : Tendsto
      (fun N => 1 - survivalProb S C.Q C.mu N) atTop
      (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hsurv
  have hlim1 : Tendsto (fun N => ∑ k ∈ Finset.range N,
      PathEstimates.completedLayerMass S T C.Q C.U C.mu k) atTop
      (𝓝 1) := by
    have h1 : Tendsto (fun N => ENNReal.ofReal
        (1 - survivalProb S C.Q C.mu N)) atTop
        (𝓝 (ENNReal.ofReal (1 - 0))) :=
      ENNReal.tendsto_ofReal hreal
    rw [sub_zero, ENNReal.ofReal_one] at h1
    simpa [hpart] using h1
  have hlim2 : Tendsto (fun N => ∑ k ∈ Finset.range N,
      PathEstimates.completedLayerMass S T C.Q C.U C.mu k) atTop
      (𝓝 (∑' k,
        PathEstimates.completedLayerMass S T C.Q C.U C.mu k)) :=
    ENNReal.tendsto_nat_tsum _
  have hsum_eq : (∑' k,
      PathEstimates.completedLayerMass S T C.Q C.U C.mu k) = 1 :=
    tendsto_nhds_unique hlim2 hlim1
  constructor
  rw [htot, hlen, hsum_eq]

/-- Finite second moment of the episode length itself on the actual measure. -/
theorem episodeLength_memLp (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu) :
    MemLp (fun ω : Episode S T => (episodeLength S T ω.1 : ℝ)) 2
      (episodeLaw S T C C.mu) := by
  classical
  have hsub : (sspMDP S T C).Substochastic :=
    sspMDP_substochastic S T C h
  have hsumm : Summable (fun k : ℕ => ((((k + 1 : ℕ)) : ℝ)) ^ 2 * survivalProb S C.Q C.mu k) :=
    PathEstimates.summable_sq_survival S T C h habs hsub
  have hlayer : ∫⁻ ω, ‖((episodeLength S T ω.1 : ℝ)) ^ 2‖ₑ ∂episodeLaw S T C C.mu ≤
      ∑' k : ℕ, ENNReal.ofReal ((((k + 1 : ℕ) : ℝ)) ^ 2 * survivalProb S C.Q C.mu k) :=
    PathEstimates.lintegral_sq_length_le_survival S T C h
  have hnn : ∀ k : ℕ, 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * survivalProb S C.Q C.mu k := by
    intro k
    refine mul_nonneg (sq_nonneg _) ?_
    unfold survivalProb
    exact Finset.sum_nonneg fun s _ => mul_nonneg (h.mu_nonneg _)
      (Finset.prod_nonneg fun ℓ _ => h.Q_nonneg _ _)
  have hfin : ∑' k : ℕ, ENNReal.ofReal ((((k + 1 : ℕ) : ℝ)) ^ 2 * survivalProb S C.Q
    C.mu k) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm]
    exact ENNReal.ofReal_lt_top
  have hfinInt : ∫⁻ ω, ‖((episodeLength S T ω.1 : ℝ)) ^ 2‖ₑ ∂episodeLaw S T C C.mu < ⊤ :=
    lt_of_le_of_lt hlayer hfin
  have hsk : Measurable (fun sk : Skel S T => (episodeLength S T sk : ℝ)) :=
    measurable_from_top
  have hmeas : Measurable (fun ω : Episode S T => (episodeLength S T ω.1 : ℝ)) := by
    have hcomp : Measurable
        ((fun sk : Skel S T => (episodeLength S T sk : ℝ)) ∘ Prod.fst :
          Episode S T → ℝ) :=
      hsk.comp measurable_fst
    simpa only [Function.comp_def] using hcomp
  have hmeasSq : Measurable (fun ω : Episode S T => ((episodeLength S T ω.1 : ℝ)) ^ 2) :=
    hmeas.pow_const 2
  have hAES : AEStronglyMeasurable (fun ω : Episode S T => (episodeLength S T ω.1 : ℝ))
      (episodeLaw S T C C.mu) :=
    hmeas.aestronglyMeasurable
  have hHFI : HasFiniteIntegral (fun ω : Episode S T => ((episodeLength S T ω.1 : ℝ)) ^ 2)
      (episodeLaw S T C C.mu) :=
    (MeasureTheory.hasFiniteIntegral_iff_eNorm).mpr hfinInt
  have hInt : Integrable (fun ω : Episode S T => ((episodeLength S T ω.1 : ℝ)) ^ 2)
      (episodeLaw S T C C.mu) :=
    ⟨hmeasSq.aestronglyMeasurable, hHFI⟩
  exact (MeasureTheory.memLp_two_iff_integrable_sq hAES).mpr hInt

omit [Fintype T] in
/-- Second-moment control with a valid pointwise bound via the sup norm:
each visited difference including the terminal one is bounded by
`2 ‖v‖ + |y|`, with episode length `L ≥ 1` and no division by `L`. -/
theorem increment_sq_bound (v : S → ℝ) (ep : Episode S T)
    (i : S) :
    pathIncrement S T v ep i ^ 2 ≤
      (episodeLength S T ep.1 : ℝ) ^ 2 * (2 * ‖v‖ + |ep.2|) ^ 2 := by
  classical
  obtain ⟨⟨k, s, j⟩, y⟩ := ep
  have hSharp := PathEstimates.abs_frozen_increment_le S T v (⟨⟨k, s, j⟩, y⟩ : Episode S T) i
  have hret : returnCoord S T (⟨⟨k, s, j⟩, y⟩ : Episode S T) = y := rfl
  have hL : (episodeLength S T (⟨k, s, j⟩ : Skel S T) : ℝ) = ((k + 1 : ℕ) : ℝ) := rfl
  have hL1 : (1 : ℝ) ≤ (episodeLength S T (⟨k, s, j⟩ : Skel S T) : ℝ) := by
    rw [hL]
    exact_mod_cast Nat.le_add_left 1 k
  have hMnn : 0 ≤ 2 * ‖v‖ + |y| :=
    add_nonneg (mul_nonneg (by norm_num) (norm_nonneg v)) (abs_nonneg _)
  have hyle : |y| ≤ (episodeLength S T (⟨k, s, j⟩ : Skel S T) : ℝ) * |y| := by
    calc |y| = 1 * |y| := by ring
      _ ≤ (episodeLength S T (⟨k, s, j⟩ : Skel S T) : ℝ) * |y| :=
        mul_le_mul_of_nonneg_right hL1 (abs_nonneg _)
  have hbound : |pathIncrement S T v (⟨⟨k, s, j⟩, y⟩ : Episode S T) i| ≤
      (episodeLength S T (⟨k, s, j⟩ : Skel S T) : ℝ) * (2 * ‖v‖ + |y|) := by
    calc |pathIncrement S T v (⟨⟨k, s, j⟩, y⟩ : Episode S T) i|
        ≤ 2 * ‖v‖ * (episodeLength S T (⟨k, s, j⟩ : Skel S T) : ℝ) +
          |returnCoord S T (⟨⟨k, s, j⟩, y⟩ : Episode S T)| := hSharp
      _ = 2 * ‖v‖ * (episodeLength S T (⟨k, s, j⟩ : Skel S T) : ℝ) + |y| := by rw [hret]
      _ ≤ (episodeLength S T (⟨k, s, j⟩ : Skel S T) : ℝ) * (2 * ‖v‖ + |y|) := by
          have hrw : (episodeLength S T (⟨k, s, j⟩ : Skel S T) : ℝ) * (2 * ‖v‖ + |y|) =
              2 * ‖v‖ * (episodeLength S T (⟨k, s, j⟩ : Skel S T) : ℝ) +
                (episodeLength S T (⟨k, s, j⟩ : Skel S T) : ℝ) * |y| := by ring
          rw [hrw]
          exact add_le_add le_rfl hyle
  rw [abs_le] at hbound
  obtain ⟨hlo, hhi⟩ := hbound
  rw [← mul_pow]
  exact sq_le_sq' hlo hhi

/-- Pre-episode measurability of the current table. -/
theorem tdIterate_premeas (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu)
    (V₀ : S → ℝ) (a : ℕ → ℝ) (n : ℕ) (i : S) :
    StronglyMeasurable[preEpisodeMeas S T n]
      (fun ω : ℕ → Episode S T => tdIterate S T C V₀ a ω n i) := by
  classical
  -- Evaluation at `m < n` is measurable for the sup comap.
  have hEval : ∀ m : ℕ, m < n →
      Measurable[preEpisodeMeas S T n] (fun ω : ℕ → Episode S T => ω m) := by
    intro m hmn
    apply Measurable.of_comap_le
    have hle := le_iSup (fun k : Fin n =>
      MeasurableSpace.comap (fun ω : ℕ → Episode S T => ω (k : ℕ)) inferInstance)
      ⟨m, hmn⟩
    simpa using hle
  let : MeasurableSpace (ℕ → Episode S T) := preEpisodeMeas S T n
  -- All coordinates at once, by induction on `m ≤ n`.
  have key : ∀ m : ℕ, m ≤ n → ∀ j : S,
      Measurable[preEpisodeMeas S T n]
        (fun ω : ℕ → Episode S T => tdIterate S T C V₀ a ω m j) := by
    intro m
    induction m with
    | zero =>
      intro _ j
      exact measurable_const
    | succ m ih =>
      intro hle j
      have hmn : m < n := Nat.lt_of_succ_le hle
      have hmle : m ≤ n := Nat.le_of_lt hmn
      have hEv := hEval m hmn
      have hTab : Measurable[preEpisodeMeas S T n]
          (fun ω : ℕ → Episode S T => (fun s => tdIterate S T C V₀ a ω m s)) := by
        exact Measurable.of_eval (fun s => ih hmle s)
      have hIncr : Measurable[preEpisodeMeas S T n]
          (fun ω : ℕ → Episode S T =>
            pathIncrement S T (fun s => tdIterate S T C V₀ a ω m s) (ω m) j) := by
        have hpair := hTab.prodMk hEv
        have hcomp := (PathEstimates.measurable_joint_frozen_increment S T j).comp hpair
        simpa only [Function.comp_def] using hcomp
      have hPrev : Measurable[preEpisodeMeas S T n]
          (fun ω : ℕ → Episode S T => tdIterate S T C V₀ a ω m j) :=
        ih hmle j
      have hsucc : (fun ω : ℕ → Episode S T => tdIterate S T C V₀ a ω (m + 1) j) =
          (fun ω : ℕ → Episode S T =>
            tdIterate S T C V₀ a ω m j +
              a m * pathIncrement S T (fun s => tdIterate S T C V₀ a ω m s) (ω m) j) := by
        funext ω
        rfl
      rw [hsucc]
      exact hPrev.add (measurable_const.mul hIncr)
  exact (key n (le_refl n) i).stronglyMeasurable

/-- Finite expected visits, as square-integrability of the real count. -/
theorem expectedVisits_memLp (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu) (i : S) :
    MemLp (fun ω : Episode S T => (visitCount S T i ω.1 : ℝ)) 2
      (episodeLaw S T C C.mu) := by
  have hle : ∀ sk : Skel S T, visitCount S T i sk ≤ episodeLength S T sk := by
    intro sk
    unfold visitCount episodeLength
    classical
    calc (Finset.univ.filter fun ℓ : Fin (sk.1 + 1) => (sk.2).1 ℓ = i).card
        ≤ (Finset.univ : Finset (Fin (sk.1 + 1))).card :=
          Finset.card_filter_le _ _
      _ = sk.1 + 1 := by simp [Finset.card_univ, Fintype.card_fin]
  have hlen : MemLp (fun ω : Episode S T => (episodeLength S T ω.1 : ℝ)) 2
      (episodeLaw S T C C.mu) :=
    episodeLength_memLp S T C h habs
  have hsk : Measurable (fun sk : Skel S T => (visitCount S T i sk : ℝ)) :=
    measurable_from_top
  have hfmeas : Measurable (fun ω : Episode S T => (visitCount S T i ω.1 : ℝ)) := by
    have hcomp : Measurable
        ((fun sk : Skel S T => (visitCount S T i sk : ℝ)) ∘ Prod.fst :
          Episode S T → ℝ) :=
      hsk.comp measurable_fst
    simpa only [Function.comp_def] using hcomp
  have hfae : AEStronglyMeasurable
      (fun ω : Episode S T => (visitCount S T i ω.1 : ℝ))
      (episodeLaw S T C C.mu) :=
    hfmeas.aestronglyMeasurable
  refine MemLp.mono' hlen hfae (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (hle ω.1)

/-- Positive expected visits at every accessible state, using absorption of
the chain from the start law. -/
theorem expectedVisits_pos (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu) (i : S)
    (hi : Accessible S T C i) :
    0 < expectedVisits S T C i := by
  classical
  obtain ⟨n₀, s₀, hlast₀, hpos₀⟩ := hi
  let mark : ∀ k, (Fin (k + 1) → S) → Prop :=
    fun k s => ∃ ℓ : Fin (k + 1), s ℓ = i
  have hpersist_gen : ∀ (k : ℕ) (s : Fin (k + 1) → S), mark k s → ∀ (a : S),
      mark (k + 1) (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s)) := by
    intro k s hs a
    obtain ⟨ℓ, hℓ⟩ := hs
    refine ⟨ℓ.castSucc, ?_⟩
    have hcast : (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s)) ℓ.castSucc = s ℓ :=
      Fin.snoc_castSucc (α := fun _ : Fin (k + 1 + 1) => S) a s ℓ
    rw [hcast, hℓ]
  have hpre_nn : ∀ (k : ℕ) (s : Fin (k + 1) → S),
      0 ≤ PathEstimates.prefixMassAt S T C C.mu k s := by
    intro k s
    unfold PathEstimates.prefixMassAt
    exact mul_nonneg (h.mu_nonneg _) (Finset.prod_nonneg fun ℓ _ => h.Q_nonneg _ _)
  -- Find a marked path with positive real exit weight, via the helper.
  have htriple : ∃ k s j, mark k s ∧
      0 < PathEstimates.prefixMassAt S T C C.mu k s * C.U (s (Fin.last k)) j := by
    by_contra hcon
    push Not at hcon
    have hexit_zero : ∀ (k : ℕ) (s : Fin (k + 1) → S) (j : T),
        (@ite ℝ (mark k s) (Classical.propDecidable (mark k s))
          (PathEstimates.prefixMassAt S T C C.mu k s) 0) *
          C.U (s (Fin.last k)) j = 0 := by
      intro k s j
      by_cases hm : mark k s
      · simp only [hm, ite_true]
        have hle := hcon k s j hm
        have hnn := mul_nonneg (hpre_nn k s) (h.U_nonneg (s (Fin.last k)) j)
        linarith
      · simp [hm]
    have hmono : ∀ k, PathEstimates.markedMass S T C C.mu k (mark k) ≤
        PathEstimates.markedMass S T C C.mu (k + 1) (mark (k + 1)) := by
      intro k
      have hle := PathEstimates.marked_prefix_mass_le_continue_add_exit S T C h
        C.mu (fun s => h.mu_nonneg s) mark k (hpersist_gen k)
      have hexit : ∑ s : Fin (k + 1) → S, ∑ j : T,
          (@ite ℝ (mark k s) (Classical.propDecidable (mark k s))
            (PathEstimates.prefixMassAt S T C C.mu k s) 0) *
            C.U (s (Fin.last k)) j = 0 := by
        apply Finset.sum_eq_zero
        intro s _
        apply Finset.sum_eq_zero
        intro j _
        exact hexit_zero k s j
      rw [hexit, add_zero] at hle
      exact hle
    -- The accessible prefix itself is marked and carries positive mass.
    have hmark₀ : mark n₀ s₀ := ⟨Fin.last n₀, hlast₀⟩
    have hMpos : 0 < PathEstimates.markedMass S T C C.mu n₀ (mark n₀) := by
      unfold PathEstimates.markedMass
      have hval : 0 < PathEstimates.prefixMassAt S T C C.mu n₀ s₀ := hpos₀
      have hif : (@ite ℝ (mark n₀ s₀) (Classical.propDecidable (mark n₀ s₀))
        (PathEstimates.prefixMassAt S T C C.mu n₀ s₀) 0) =
          PathEstimates.prefixMassAt S T C C.mu n₀ s₀ := by
        simp [hmark₀]
      have hnn : ∀ t ∈ (Finset.univ : Finset (Fin (n₀ + 1) → S)),
          0 ≤ (@ite ℝ (mark n₀ t) (Classical.propDecidable (mark n₀ t))
            (PathEstimates.prefixMassAt S T C C.mu n₀ t) 0) := by
        intro t _
        by_cases hm : mark n₀ t
        · simp only [hm, ite_true]
          exact hpre_nn n₀ t
        · simp [hm]
      have hle := Finset.single_le_sum
        (f := fun t => @ite ℝ (mark n₀ t) (Classical.propDecidable (mark n₀ t))
          (PathEstimates.prefixMassAt S T C C.mu n₀ t) 0)
        hnn (Finset.mem_univ s₀)
      rw [hif] at hle
      exact lt_of_lt_of_le hval hle
    have hMle_surv : ∀ n, PathEstimates.markedMass S T C C.mu n (mark n) ≤
        survivalProb S C.Q C.mu n := by
      intro n
      unfold PathEstimates.markedMass survivalProb
      apply Finset.sum_le_sum
      intro s _
      by_cases hm : mark n s
      · simp [hm, PathEstimates.prefixMassAt]
      · simp only [hm, ite_false]
        exact hpre_nn n s
    have hev : ∀ᶠ n in atTop, survivalProb S C.Q C.mu n <
        PathEstimates.markedMass S T C C.mu n₀ (mark n₀) :=
      habs.eventually (Iio_mem_nhds hMpos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hbad := hN (max n₀ N) (le_max_right _ _)
    have hgood : PathEstimates.markedMass S T C C.mu n₀ (mark n₀) ≤
        PathEstimates.markedMass S T C C.mu (max n₀ N) (mark (max n₀ N)) :=
      monotone_nat_of_le_succ hmono (le_max_left n₀ N)
    have hle2 := hMle_surv (max n₀ N)
    linarith
  obtain ⟨k, s, j, hmark, hpos⟩ := htriple
  -- Transfer the positive real weight to the skeleton cylinder.
  have hmu_nn : 0 ≤ C.mu (s 0) * (∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ)) :=
    mul_nonneg (h.mu_nonneg _) (Finset.prod_nonneg fun ℓ _ => h.Q_nonneg _ _)
  have hpre_eq : PathEstimates.prefixMassAt S T C C.mu k s =
      C.mu (s 0) * ∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ) := rfl
  rw [hpre_eq] at hpos
  let sk : Skel S T := ⟨k, s, j⟩
  have hskel_pos : 0 < skelWeight S T C.Q C.U C.mu sk := by
    have hreal_pos : 0 < C.mu (s 0) *
        (∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ)) * C.U (s (Fin.last k)) j := hpos
    have hofReal : skelWeight S T C.Q C.U C.mu sk =
        ENNReal.ofReal (C.mu (s 0)) *
          (∏ ℓ : Fin k, ENNReal.ofReal (C.Q (s ℓ.castSucc) (s ℓ.succ))) *
          ENNReal.ofReal (C.U (s (Fin.last k)) j) := rfl
    rw [hofReal, ← ENNReal.ofReal_prod_of_nonneg (fun ℓ _ => h.Q_nonneg _ _),
      ← ENNReal.ofReal_mul (h.mu_nonneg _),
      ← ENNReal.ofReal_mul hmu_nn]
    exact ENNReal.ofReal_pos.mpr hreal_pos
  have hmeas_map : Measurable (fun y : ℝ => (sk, y)) :=
    measurable_const.prodMk measurable_id
  have hmeas_cyl : MeasurableSet ({sk} ×ˢ Set.univ : Set (Skel S T × ℝ)) :=
    MeasurableSet.prod (by trivial) MeasurableSet.univ
  have hpre_cyl : (fun y : ℝ => (sk, y)) ⁻¹' ({sk} ×ˢ Set.univ) = Set.univ := by
    ext y
    simp
  have hterm_one : C.rho j Set.univ = 1 := (h.rho_prob j).measure_univ
  have hcyl_eq : (skelWeight S T C.Q C.U C.mu sk •
      Measure.map (fun y : ℝ => (sk, y)) (C.rho j)) ({sk} ×ˢ Set.univ) =
      skelWeight S T C.Q C.U C.mu sk := by
    rw [smul_apply, smul_eq_mul]
    have hmap_one : (Measure.map (fun y : ℝ => (sk, y)) (C.rho j))
        ({sk} ×ˢ Set.univ) = 1 := by
      rw [Measure.map_apply (μ := C.rho j) hmeas_map hmeas_cyl, hpre_cyl, hterm_one]
    rw [hmap_one, mul_one]
  have hdom := Measure.le_sum (fun sk : Skel S T =>
    skelWeight S T C.Q C.U C.mu sk •
      Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2)) sk
  have hcyl_pos : 0 < episodeLaw S T C C.mu ({sk} ×ˢ Set.univ) := by
    unfold episodeLaw
    have hle := hdom ({sk} ×ˢ Set.univ)
    change (skelWeight S T C.Q C.U C.mu sk •
      Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2)) ({sk} ×ˢ Set.univ) ≤ _ at hle
    have hskj : sk.2.2 = j := rfl
    rw [hskj] at hle
    rw [hcyl_eq] at hle
    exact lt_of_lt_of_le hskel_pos hle
  -- The cylinder sits in the support of the visit count.
  obtain ⟨ℓ₀, hℓ₀⟩ := hmark
  have hmem : ℓ₀ ∈ Finset.univ.filter (fun ℓ : Fin (k + 1) => s ℓ = i) := by
    simp [hℓ₀]
  have hne : (Finset.univ.filter fun ℓ : Fin (k + 1) => s ℓ = i).Nonempty :=
    ⟨ℓ₀, hmem⟩
  have hcount_pos : 0 < visitCount S T i sk := by
    unfold visitCount
    simp only [sk]
    exact Finset.card_pos.mpr hne
  have hsup : ({sk} ×ˢ Set.univ) ⊆ Function.support
      (fun ω : Episode S T => (visitCount S T i ω.1 : ℝ)) := by
    intro ω hω
    have h1 := (Set.mem_prod.mp hω).1
    have h2 := Set.mem_singleton_iff.mp h1
    simp only [Function.mem_support, ne_eq]
    have hcon : ω.1 = sk := h2
    rw [hcon]
    exact Nat.cast_ne_zero.mpr (ne_of_gt hcount_pos)
  have hsup_pos : 0 < episodeLaw S T C C.mu (Function.support
      (fun ω : Episode S T => (visitCount S T i ω.1 : ℝ))) :=
    lt_of_lt_of_le hcyl_pos (MeasureTheory.measure_mono hsup)
  have hprob : IsProbabilityMeasure (episodeLaw S T C C.mu) :=
    episodeLaw_isProbability S T C h habs
  have hmemLp : MemLp (fun ω : Episode S T => (visitCount S T i ω.1 : ℝ)) 2
      (episodeLaw S T C C.mu) :=
    expectedVisits_memLp S T C h habs i
  have hint : Integrable (fun ω : Episode S T => (visitCount S T i ω.1 : ℝ))
      (episodeLaw S T C C.mu) :=
    hmemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hnn_fun : 0 ≤ (fun ω : Episode S T => (visitCount S T i ω.1 : ℝ)) :=
    fun ω => Nat.cast_nonneg _
  unfold expectedVisits
  exact (MeasureTheory.integral_pos_iff_support_of_nonneg hnn_fun hint).mpr hsup_pos

/-- The actual target-return coordinate from a point-mass start at each
accessible `i` is integrable. -/
theorem target_integrable [DecidableEq S] (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu)
    (i : S) (hi : Accessible S T C i) :
    Integrable (returnCoord S T) (episodeLaw S T C (diracVec S i)) := by
  classical
  -- Point-mass initial law and its support inside accessible states.
  have hnu_nn : ∀ s, 0 ≤ diracVec S i s := by
    intro s
    unfold diracVec
    split_ifs <;> norm_num
  have hnu_sum : ∑ s, diracVec S i s = 1 := by
    unfold diracVec
    simp
  have hsupp : ∀ s, 0 < diracVec S i s → Accessible S T C s := by
    intro s hs
    by_cases heq : s = i
    · subst heq
      exact hi
    · unfold diracVec at hs
      simp [heq] at hs
  have hterm : ∀ j, TerminalReachable S T C j →
      ∫⁻ y, (fun _ : ℝ => (1 : ℝ≥0∞)) y ∂C.rho j ≤ 1 := by
    intro j _
    let : IsProbabilityMeasure (C.rho j) := h.rho_prob j
    simp
  have hbound := PathEstimates.lintegral_return_le_startMass_mul S T C (diracVec S i)
    h.Q_nonneg h.U_nonneg h.row_sum hnu_nn hsupp
    (fun _ : ℝ => (1 : ℝ≥0∞)) measurable_const 1 hterm
  have hLHS : ∫⁻ ω : Episode S T, (fun _ : ℝ => (1 : ℝ≥0∞)) (returnCoord S T ω)
      ∂episodeLaw S T C (diracVec S i) = episodeLaw S T C (diracVec S i) Set.univ := by
    simp
  have hRHS : ENNReal.ofReal (∑ s, diracVec S i s) * 1 ≤ 1 := by
    rw [hnu_sum, ENNReal.ofReal_one, mul_one]
  have hfin : episodeLaw S T C (diracVec S i) Set.univ < ⊤ := by
    rw [← hLHS]
    calc ∫⁻ ω : Episode S T, (fun _ : ℝ => (1 : ℝ≥0∞)) (returnCoord S T ω)
          ∂episodeLaw S T C (diracVec S i)
        ≤ ENNReal.ofReal (∑ s, diracVec S i s) * 1 := hbound
      _ ≤ 1 := hRHS
      _ < ⊤ := ENNReal.one_lt_top
  have : IsFiniteMeasure (episodeLaw S T C (diracVec S i)) :=
    (MeasureTheory.isFiniteMeasure_iff _).mpr hfin
  have hmem : MemLp (returnCoord S T) 2 (episodeLaw S T C (diracVec S i)) :=
    PathEstimates.returnCoord_memLp_two_supported S T C h (diracVec S i) hnu_nn hsupp
  exact hmem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- Mean drift identity: `E G i (v, e) = d i * ((Q v + h) i - v i)`. -/
theorem mean_drift (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu)
    (v : S → ℝ) (i : S) :
    expectedIncrement S T C v i =
      expectedVisits S T C i *
        ((∑ s', C.Q i s' * v s') + meanReward S T C i - v i) := by
  classical
  set c : ℝ := (∑ s', C.Q i s' * v s') + meanReward S T C i - v i with hc_def
  set a : S → S → ℝ := fun s j => if s = i then v j - v i - c else 0 with ha_def
  set b : S → T → ℝ := fun s z => if s = i then (∫ y, y ∂C.rho z) - v i - c else 0 with hb_def
  have hsupp : ∀ s, 0 < C.mu s → Accessible S T C s := by
    intro s hs
    exact ⟨0, fun _ => s, rfl, by simpa using hs⟩
  have hzero : ∀ s, (∑ j, C.Q s j * a s j) + (∑ z, C.U s z * b s z) = 0 := by
    intro s
    by_cases hs : s = i
    · subst s
      simp only [ha_def, hb_def, ite_eq_left rfl]
      have eQ : ∀ j, C.Q i j * (v j - v i - c)
          = C.Q i j * v j - C.Q i j * (v i + c) := fun j => by ring
      have eU : ∀ z, C.U i z * ((∫ y, y ∂C.rho z) - v i - c)
          = C.U i z * (∫ y, y ∂C.rho z) - C.U i z * (v i + c) := fun z => by ring
      rw [Finset.sum_congr rfl (fun j _ => eQ j),
        Finset.sum_congr rfl (fun z _ => eU z)]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul]
      have hmean : meanReward S T C i
          = ∑ z, C.U i z * (∫ y, y ∂C.rho z) := rfl
      have hreg : ((∑ j : S, C.Q i j * v j) - (∑ j : S, C.Q i j) * (v i + c)) +
          ((∑ z : T, C.U i z * (∫ y, y ∂C.rho z)) -
            (∑ z : T, C.U i z) * (v i + c))
          = ((∑ s', C.Q i s' * v s') + meanReward S T C i)
            - ((∑ j, C.Q i j) + (∑ z, C.U i z)) * (v i + c) := by
        rw [hmean]; ring
      rw [hreg, h.row_sum i, one_mul]
      simp only [hc_def]
      ring
    · simp only [ha_def, hb_def, ite_eq_right hs, mul_zero,
        Finset.sum_const_zero, add_zero]
  let : IsProbabilityMeasure (episodeLaw S T C C.mu) :=
    episodeLaw_isProbability S T C h habs
  have hRet : MemLp (returnCoord S T) 2 (episodeLaw S T C C.mu) :=
    PathEstimates.returnCoord_memLp_two_supported S T C h C.mu h.mu_nonneg hsupp
  have hLen : MemLp (fun ω : Episode S T => (episodeLength S T ω.1 : ℝ)) 2
      (episodeLaw S T C C.mu) :=
    episodeLength_memLp S T C h habs
  have hVisLp : MemLp (fun ω : Episode S T => (visitCount S T i ω.1 : ℝ)) 2
      (episodeLaw S T C C.mu) :=
    expectedVisits_memLp S T C h habs i
  have hB : MemLp (fun e : Episode S T => 2 * ‖v‖ + |e.2|) 2
      (episodeLaw S T C C.mu) := by
    have hconst : MemLp (fun _ : Episode S T => (2 * ‖v‖ : ℝ)) 2
        (episodeLaw S T C C.mu) :=
      MeasureTheory.memLp_const _
    have habsR : MemLp (fun e : Episode S T => |e.2|) 2
        (episodeLaw S T C C.mu) := by
      simpa only [returnCoord, Real.norm_eq_abs] using hRet.norm
    exact hconst.add habsR
  have hLB : Integrable
      (fun e : Episode S T => (episodeLength S T e.1 : ℝ) * (2 * ‖v‖ + |e.2|))
      (episodeLaw S T C C.mu) :=
    hLen.integrable_mul hB
  have hmeasC : Measurable (fun e : Episode S T =>
      pathIncrement S T v e i - (visitCount S T i e.1 : ℝ) * c) :=
    PathEstimates.measurable_pathIncrement_sub_visits S T v i c
  have hmeasG : Measurable (fun e : Episode S T => pathIncrement S T v e i) := by
    have h0 := PathEstimates.measurable_pathIncrement_sub_visits S T v i (0 : ℝ)
    simpa using h0
  have hsq : ∀ e : Episode S T, (pathIncrement S T v e i) ^ 2
      ≤ ((episodeLength S T e.1 : ℝ) * (2 * ‖v‖ + |e.2|)) ^ 2 := by
    intro e
    have hbase := increment_sq_bound S T v e i
    simpa only [mul_pow] using hbase
  have hnorm : ∀ᵐ e ∂(episodeLaw S T C C.mu),
      ‖pathIncrement S T v e i‖ ≤ (episodeLength S T e.1 : ℝ) * (2 * ‖v‖ + |e.2|) := by
    filter_upwards with e
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (hsq e)
      (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  have hG : Integrable (fun e : Episode S T => pathIncrement S T v e i)
      (episodeLaw S T C C.mu) :=
    MeasureTheory.Integrable.mono' hLB hmeasG.aestronglyMeasurable hnorm
  have hVis1 : Integrable (fun e : Episode S T => (visitCount S T i e.1 : ℝ))
      (episodeLaw S T C C.mu) :=
    hVisLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hCentered : Integrable (fun e : Episode S T =>
      pathIncrement S T v e i - (visitCount S T i e.1 : ℝ) * c)
      (episodeLaw S T C C.mu) :=
    hG.sub (hVis1.mul_const c)
  have hHas : HasSum (fun k => PathEstimates.completedCharge S T C C.mu a b k)
      (∫ e, (pathIncrement S T v e i - (visitCount S T i e.1 : ℝ) * c)
        ∂episodeLaw S T C C.mu) :=
    PathEstimates.hasSum_completedCharge_centered S T C h C.mu
      h.mu_nonneg hsupp v i c hCentered
  have hsumm0 := PathEstimates.summable_sq_survival S T C h habs
    (sspMDP_substochastic S T C h)
  have hsumm : Summable
      (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * survivalProb S C.Q C.mu k) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hsumm0
  have hTend0 : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N,
        PathEstimates.completedCharge S T C C.mu a b k)
      Filter.atTop (nhds 0) :=
    PathEstimates.sum_completedCharge_tendsto_zero S T C C.mu
      h.mu_nonneg h.Q_nonneg h.row_sum a b hzero hsumm
  have hTendI : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N,
        PathEstimates.completedCharge S T C C.mu a b k)
      Filter.atTop (nhds (∫ e, (pathIncrement S T v e i
        - (visitCount S T i e.1 : ℝ) * c) ∂episodeLaw S T C C.mu)) :=
    hHas.tendsto_sum_nat
  have hInt0 : (∫ e, (pathIncrement S T v e i
      - (visitCount S T i e.1 : ℝ) * c) ∂episodeLaw S T C C.mu) = 0 :=
    tendsto_nhds_unique hTendI hTend0
  have hsplit : (∫ e, (pathIncrement S T v e i
      - (visitCount S T i e.1 : ℝ) * c) ∂episodeLaw S T C C.mu)
      = (∫ e, pathIncrement S T v e i ∂episodeLaw S T C C.mu)
        - (∫ e, (visitCount S T i e.1 : ℝ) ∂episodeLaw S T C C.mu) * c := by
    rw [MeasureTheory.integral_sub hG (hVis1.mul_const c),
      MeasureTheory.integral_mul_const]
  have hfin : (∫ e, pathIncrement S T v e i ∂episodeLaw S T C C.mu)
      = (∫ e, (visitCount S T i e.1 : ℝ) ∂episodeLaw S T C C.mu) * c := by
    have hrew : (∫ e, pathIncrement S T v e i ∂episodeLaw S T C C.mu)
        - (∫ e, (visitCount S T i e.1 : ℝ) ∂episodeLaw S T C C.mu) * c = 0 := by
      rw [← hsplit]
      exact hInt0
    exact sub_eq_zero.mp hrew
  have hdone : expectedIncrement S T C v i = expectedVisits S T C i * c := hfin
  exact hdone

/-- Potential-sum identification: partial sums of the genuine matrix powers
of the SSP transient matrix applied to `h` converge to the Dirac-start
episode-return integral at each accessible state. -/
theorem trueValue_eq_potential_sum [DecidableEq S] (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu) (i : S)
    (hi : Accessible S T C i) :
    Tendsto (fun N => ∑ k ∈ Finset.range N,
      ∑ s', ((transitionMatrix (sspMDP S T C) (fun _ => ()) ^ k) i s') *
        meanReward S T C s') atTop
      (𝓝 (trueValue S T C i)) := by
  classical
  set P : Matrix S S ℝ := transitionMatrix (sspMDP S T C) (fun _ => ()) with hP
  set nu : S → ℝ := diracVec S i with hnu
  have hnu_nn : ∀ a, 0 ≤ nu a := by
    intro a
    rw [hnu]
    unfold diracVec
    by_cases ha : a = i <;> simp [ha]
  have hInt : Integrable (returnCoord S T) (episodeLaw S T C nu) :=
    target_integrable S T C h habs i hi
  have hHasSum : HasSum (fun sk : Skel S T =>
      ∫ ω, returnCoord S T ω ∂(skelWeight S T C.Q C.U nu sk •
        Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2)))
      (∫ ω, returnCoord S T ω ∂episodeLaw S T C nu) := by
    unfold episodeLaw
    exact MeasureTheory.hasSum_integral_measure hInt
  have hLayer : ∀ sk : Skel S T,
      (∫ ω, returnCoord S T ω ∂(skelWeight S T C.Q C.U nu sk •
        Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2))) =
      (skelWeight S T C.Q C.U nu sk).toReal * ∫ y, y ∂C.rho sk.2.2 := by
    intro sk
    rw [MeasureTheory.integral_smul_measure]
    congr 1
    have hphi : Measurable (fun y : ℝ => (sk, y)) :=
      measurable_const.prodMk measurable_id
    have hsm : StronglyMeasurable (returnCoord S T : Episode S T → ℝ) :=
      measurable_snd.stronglyMeasurable
    have hmap := MeasureTheory.integral_map_of_stronglyMeasurable hphi hsm
      (μ := C.rho sk.2.2) (f := returnCoord S T)
    simpa [returnCoord] using hmap
  have hWeight : ∀ sk : Skel S T, (skelWeight S T C.Q C.U nu sk).toReal =
      nu (sk.2.1 0) * (∏ ℓ : Fin sk.1, C.Q (sk.2.1 ℓ.castSucc) (sk.2.1 ℓ.succ)) *
        C.U (sk.2.1 (Fin.last sk.1)) sk.2.2 := by
    intro sk
    obtain ⟨k, s, j⟩ := sk
    simp only [skelWeight, ENNReal.toReal_mul, ENNReal.toReal_prod,
      ENNReal.toReal_ofReal (hnu_nn _), ENNReal.toReal_ofReal (h.U_nonneg _ _)]
    congr 1
    congr 1
    apply Finset.prod_congr rfl
    intro ℓ _
    exact ENNReal.toReal_ofReal (h.Q_nonneg _ _)
  have hEnd : ∀ (k : ℕ) (v : S → ℝ),
      (∑ s : Fin (k + 1) → S, PathEstimates.prefixMassAt S T C nu k s *
        v (s (Fin.last k))) =
      ∑ j, (Matrix.vecMul nu (P ^ k)) j * v j := by
    intro k v
    have hbase := PathEstimates.weighted_paths_eq_vecMul S T C nu k v
    simpa [PathEstimates.prefixMassAt, hP] using hbase
  have hVec : ∀ (k : ℕ) (s' : S), (Matrix.vecMul nu (P ^ k)) s' = ((P ^ k) i s') := by
    intro k s'
    simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, hnu, diracVec,
      ite_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [hbi]
    · simp
  have hGroup : HasSum (fun k : ℕ => ∑ s : Fin (k + 1) → S, ∑ j : T,
        (skelWeight S T C.Q C.U nu ⟨k, s, j⟩).toReal * ∫ y, y ∂C.rho j)
      (∫ ω, returnCoord S T ω ∂episodeLaw S T C nu) := by
    have hbase : HasSum (fun sk : Skel S T =>
        (skelWeight S T C.Q C.U nu sk).toReal * ∫ y, y ∂C.rho sk.2.2)
        (∫ ω, returnCoord S T ω ∂episodeLaw S T C nu) := by
      simpa only [hLayer] using hHasSum
    have hfib : ∀ k : ℕ, HasSum (fun c : (Fin (k + 1) → S) × T =>
        (skelWeight S T C.Q C.U nu ⟨k, c.1, c.2⟩).toReal * ∫ y, y ∂C.rho c.2)
        (∑ s : Fin (k + 1) → S, ∑ j : T,
          (skelWeight S T C.Q C.U nu ⟨k, s, j⟩).toReal * ∫ y, y ∂C.rho j) := by
      intro k
      have hfin := hasSum_fintype (fun c : (Fin (k + 1) → S) × T =>
        (skelWeight S T C.Q C.U nu ⟨k, c.1, c.2⟩).toReal * ∫ y, y ∂C.rho c.2)
      simpa [Fintype.sum_prod_type] using hfin
    exact HasSum.sigma hbase hfib
  have hCollapse : ∀ k : ℕ, (∑ s : Fin (k + 1) → S, ∑ j : T,
        (skelWeight S T C.Q C.U nu ⟨k, s, j⟩).toReal * ∫ y, y ∂C.rho j) =
      (∑ s : Fin (k + 1) → S, PathEstimates.prefixMassAt S T C nu k s *
        meanReward S T C (s (Fin.last k))) := by
    intro k
    apply Finset.sum_congr rfl
    intro s _
    unfold meanReward
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hW := hWeight (⟨k, s, j⟩ : Skel S T)
    simp only at hW
    rw [hW]
    unfold PathEstimates.prefixMassAt
    ring
  have hMatrix : ∀ k : ℕ, (∑ s : Fin (k + 1) → S,
        PathEstimates.prefixMassAt S T C nu k s * meanReward S T C (s (Fin.last k))) =
      ∑ s', ((P ^ k) i s') * meanReward S T C s' := by
    intro k
    have hend := hEnd k (meanReward S T C)
    rw [hend]
    apply Finset.sum_congr rfl
    intro s' _
    rw [hVec k s']
  have hFun : (fun k : ℕ => ∑ s : Fin (k + 1) → S, ∑ j : T,
        (skelWeight S T C.Q C.U nu ⟨k, s, j⟩).toReal * ∫ y, y ∂C.rho j) =
      (fun k : ℕ => ∑ s', ((P ^ k) i s') * meanReward S T C s') := by
    funext k
    exact (hCollapse k).trans (hMatrix k)
  have hGroup2 := hGroup
  rw [hFun] at hGroup2
  have hFinal : HasSum (fun k : ℕ => ∑ s', ((P ^ k) i s') * meanReward S T C s')
      (trueValue S T C i) := by
    simpa only [trueValue, hnu] using hGroup2
  simpa only [hP] using hFinal.tendsto_sum_nat

/-- Bellman equation for the true value at accessible states. -/
theorem trueValue_bellman [DecidableEq S] (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu) (i : S)
    (hi : Accessible S T C i) :
    trueValue S T C i = meanReward S T C i +
      ∑ s', C.Q i s' * trueValue S T C s' := by
  classical
  let M := sspMDP S T C
  let π : S → Unit := fun _ => ()
  let Op := policyBellman M 1 π
  let W : ℕ → S → ℝ := fun N => Op^[N] 0
  have hWlim : ∀ j, Accessible S T C j →
      Tendsto (fun N => W N j) atTop (𝓝 (trueValue S T C j)) := by
    intro j hj
    have hPot := trueValue_eq_potential_sum S T C h habs j hj
    have hAlg : ∀ N, W N =
        ∑ k ∈ Finset.range N,
          ((transitionMatrix M π ^ k).mulVec (fun s => M.reward s (π s))) := by
      intro N
      simpa [W, Op, M, π] using policyBellman_iterate_zero (M := M) π N
    have hEq : (fun N => ∑ k ∈ Finset.range N, ∑ s',
          ((transitionMatrix M π ^ k) j s') * meanReward S T C s') =ᶠ[atTop]
        (fun N => W N j) := by
      filter_upwards with N
      rw [hAlg N, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      rfl
    exact Filter.Tendsto.congr' hEq hPot
  have hStep : ∀ N, W (N + 1) i =
      meanReward S T C i + ∑ j, C.Q i j * W N j := by
    intro N
    have h1 : W (N + 1) = Op (W N) := Function.iterate_succ_apply' Op N 0
    have h2 := policyBellman_one_eq (M := M) π (W N)
    have h3 : Op (W N) i = meanReward S T C i + ∑ j, C.Q i j * W N j :=
      congrFun h2 i
    rw [h1]
    exact h3
  have hTerm : ∀ j, Tendsto (fun N => C.Q i j * W N j) atTop
      (𝓝 (C.Q i j * trueValue S T C j)) := by
    intro j
    by_cases hQ : C.Q i j = 0
    · simp only [hQ, zero_mul]
      exact tendsto_const_nhds
    · have hpos : 0 < C.Q i j :=
        lt_of_le_of_ne (h.Q_nonneg i j) (Ne.symm hQ)
      have hj : Accessible S T C j :=
        PathEstimates.accessible_of_pos_transition S T C i j hi hpos
      exact Filter.Tendsto.const_mul _ (hWlim j hj)
  have hSum : Tendsto (fun N => ∑ j, C.Q i j * W N j) atTop
      (𝓝 (∑ j, C.Q i j * trueValue S T C j)) :=
    tendsto_finsetSum Finset.univ (fun j _ => hTerm j)
  have hRHS : Tendsto (fun N => meanReward S T C i + ∑ j, C.Q i j * W N j) atTop
      (𝓝 (meanReward S T C i + ∑ j, C.Q i j * trueValue S T C j)) :=
    tendsto_const_nhds.add hSum
  have hComp : Tendsto (fun N => W (N + 1) i) atTop (𝓝 (trueValue S T C i)) := by
    have hbase := (hWlim i hi).comp (Filter.tendsto_add_atTop_nat 1)
    have hEq : ((fun j => W j i) ∘ (fun a => a + 1)) = (fun N => W (N + 1) i) := by
      funext N
      simp
    rwa [hEq] at hbase
  have hSeq : (fun N => W (N + 1) i) =
      (fun N => meanReward S T C i + ∑ j, C.Q i j * W N j) := by
    funext N
    exact hStep N
  have hLHS : Tendsto (fun N => meanReward S T C i + ∑ j, C.Q i j * W N j) atTop
      (𝓝 (trueValue S T C i)) := by
    rw [← hSeq]
    exact hComp
  exact tendsto_nhds_unique hLHS hRHS

/-- Absorption under `μ` plus full accessibility (every state accessible from
`μ`) makes the one-action policy proper on the whole space. This specialized
whole-space bridge needs the extra full-accessibility premise; it is strictly
weaker than positive mass at time zero. -/
theorem sspMDP_proper_of_absorbing_of_forall_accessible [DecidableEq S]
    (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu)
    (hacc : ∀ s, Accessible S T C s) :
    (sspMDP S T C).Proper (fun _ => ()) := by
  have hsub := sspMDP_substochastic S T C h
  apply PathEstimates.transition_row_loss_at_card _ _ hsub
  intro s
  have hlim := PathEstimates.row_mass_tendsto_zero_of_accessible S T C h habs hsub s (hacc s)
  have hev : ∀ᶠ m in atTop,
    (fun m => ∑ t, (((transitionMatrix (sspMDP S T C) (fun _ => ())) ^ m) s t)) m < 1 :=
    hlim.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  exact hev.exists

/-- Identification of the path-law value with the native SSP policy value
at every accessible coordinate, via the potential and uniqueness. This
whole-space bridge uses the same full-accessibility premise as the
whole-space properness bridge. -/
theorem trueValue_eq_sspValue [DecidableEq S] (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu)
    (hacc : ∀ s, Accessible S T C s) (i : S)
    (hi : Accessible S T C i) :
    trueValue S T C i = sspValue (sspMDP S T C) (fun _ => ()) i := by
  classical
  let M := sspMDP S T C
  let π : S → Unit := fun _ => ()
  let Op := policyBellman M 1 π
  let W : ℕ → S → ℝ := fun N => Op^[N] 0
  have hrew : ∀ s : S, M.reward s (π s) = meanReward S T C s := fun s => by
    simp [M, π, sspMDP]
  have hcoord : ∀ (j : S) (N : ℕ), W N j =
      ∑ k ∈ Finset.range N, ∑ s' : S,
        ((transitionMatrix M π ^ k) j s') * meanReward S T C s' := by
    intro j N
    have hAlg := policyBellman_iterate_zero (M := M) π N
    have hfun : W N =
        ∑ k ∈ Finset.range N,
          ((transitionMatrix M π ^ k).mulVec (fun s => M.reward s (π s))) := by
      simpa [W, Op, M, π] using hAlg
    have heval := congrFun hfun j
    rw [heval]
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mulVec_apply, dotProduct]
    rw [Finset.sum_congr rfl (fun s' _ => by rw [Matrix.row_apply, hrew s'])]
  have hWlim : ∀ j : S, Tendsto (fun N => W N j) atTop
      (𝓝 (trueValue S T C j)) := by
    intro j
    have hPot := trueValue_eq_potential_sum S T C h habs j (hacc j)
    have hEq : (fun N => ∑ k ∈ Finset.range N, ∑ s' : S,
          ((transitionMatrix M π ^ k) j s') * meanReward S T C s') =ᶠ[atTop]
        (fun N => W N j) := by
      filter_upwards with N
      exact (hcoord j N).symm
    exact Filter.Tendsto.congr' hEq hPot
  have hPi : Tendsto W atTop (𝓝 (trueValue S T C)) :=
    tendsto_pi_nhds.mpr hWlim
  have hLim : Filter.limUnder atTop W = trueValue S T C :=
    Filter.Tendsto.limUnder_eq hPi
  have hSSP : sspValue M π = Filter.limUnder atTop W := rfl
  rw [hSSP]
  exact (congrFun hLim i).symm

/-- Square-integrability of the random current table at each finite `n`. -/
theorem tdIterate_memLp (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu)
    (V₀ : S → ℝ) (a : ℕ → ℝ) (n : ℕ) (i : S) :
    MemLp (fun ω : ℕ → Episode S T => tdIterate S T C V₀ a ω n i) 2
      (streamMeasure S T C) := by
  classical
  let : IsProbabilityMeasure (episodeLaw S T C C.mu) :=
    episodeLaw_isProbability S T C h habs
  let : IsProbabilityMeasure (streamMeasure S T C) := by
    unfold streamMeasure
    infer_instance
  have hLen : MemLp (fun e : Episode S T => (episodeLength S T e.1 : ℝ)) 2
      (episodeLaw S T C C.mu) :=
    episodeLength_memLp S T C h habs
  have hsupp : ∀ s, 0 < C.mu s → Accessible S T C s := by
    intro s hs
    exact ⟨0, fun _ => s, rfl, by simpa using hs⟩
  have hRet : MemLp (returnCoord S T) 2 (episodeLaw S T C C.mu) :=
    PathEstimates.returnCoord_memLp_two_supported S T C h C.mu h.mu_nonneg hsupp
  induction n generalizing i with
  | zero =>
    have heq : (fun ω : ℕ → Episode S T => tdIterate S T C V₀ a ω 0 i) =
        (fun _ : ℕ → Episode S T => V₀ i) := rfl
    rw [heq]
    exact MeasureTheory.memLp_const _
  | succ n ih =>
    let X : (ℕ → Episode S T) → S → ℝ :=
      fun ω j => tdIterate S T C V₀ a ω n j
    have hX2 : MemLp X 2 (streamMeasure S T C) := by
      have hiff := (MeasureTheory.memLp_pi_iff (p := (2 : ℝ≥0∞))).mpr
        (fun j : S => ih j)
      simpa only [X] using hiff
    have hXmeas : @Measurable _ _ (preEpisodeMeas S T n) _ X :=
      @Measurable.of_eval (ℕ → Episode S T) S (fun _ : S => ℝ)
        (preEpisodeMeas S T n) (fun _ => inferInstance) X
        (fun j => (tdIterate_premeas S T C h habs V₀ a n j).measurable)
    have hIncr : MemLp (fun ω : ℕ → Episode S T => pathIncrement S T (X ω) (ω n) i) 2
        (streamMeasure S T C) :=
      PathEstimates.frozen_increment_memLp_two_of_past_table S T
        (episodeLaw S T C C.mu) n i X hXmeas hX2 hLen hRet
    have hPrev : MemLp (fun ω : ℕ → Episode S T => tdIterate S T C V₀ a ω n i) 2
        (streamMeasure S T C) :=
      ih i
    have hScaled : MemLp (fun ω : ℕ → Episode S T =>
        a n * pathIncrement S T (X ω) (ω n) i) 2 (streamMeasure S T C) :=
      hIncr.const_mul (a n)
    have heq : (fun ω : ℕ → Episode S T => tdIterate S T C V₀ a ω (n + 1) i) =
        (fun ω : ℕ → Episode S T => tdIterate S T C V₀ a ω n i) +
          (fun ω : ℕ → Episode S T => a n * pathIncrement S T (X ω) (ω n) i) := by
      funext ω
      rfl
    rw [heq]
    exact hPrev.add hScaled

/-- The actual random-table noise at each finite `n` is square-integrable:
`centeredNoise` at the realized pre-episode table `tdIterate ... V₀ a ω n`,
evaluated on the current episode `ω n`. -/
theorem noise_memLp (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu)
    (V₀ : S → ℝ) (a : ℕ → ℝ) (n : ℕ) (i : S)
    (hi : Accessible S T C i) :
    MemLp (fun ω : ℕ → Episode S T =>
      centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) i) 2
      (streamMeasure S T C) := by
  classical
  let : IsProbabilityMeasure (episodeLaw S T C C.mu) :=
    episodeLaw_isProbability S T C h habs
  let : IsProbabilityMeasure (streamMeasure S T C) := by
    unfold streamMeasure
    infer_instance
  let X : (ℕ → Episode S T) → S → ℝ :=
    fun ω j => tdIterate S T C V₀ a ω n j
  have hcoord : ∀ j : S, MemLp (fun ω : ℕ → Episode S T =>
      X ω j) 2 (streamMeasure S T C) :=
    fun j => tdIterate_memLp S T C h habs V₀ a n j
  have hX2 : MemLp X 2 (streamMeasure S T C) :=
    MeasureTheory.memLp_pi_iff.mpr hcoord
  have hXmeas : @Measurable _ _ (preEpisodeMeas S T n) _ X :=
    @Measurable.of_eval (ℕ → Episode S T) S (fun _ : S => ℝ)
      (preEpisodeMeas S T n) (fun _ => inferInstance) X
      (fun j => (tdIterate_premeas S T C h habs V₀ a n j).measurable)
  have hLen : MemLp (fun e : Episode S T =>
      (episodeLength S T e.1 : ℝ)) 2 (episodeLaw S T C C.mu) :=
    episodeLength_memLp S T C h habs
  have hsupp : ∀ s, 0 < C.mu s → Accessible S T C s := by
    intro s hs
    exact ⟨0, fun _ => s, rfl, by simpa using hs⟩
  have hRet : MemLp (returnCoord S T) 2
      (episodeLaw S T C C.mu) :=
    PathEstimates.returnCoord_memLp_two_supported S T C h C.mu
      h.mu_nonneg hsupp
  have hObs : MemLp (fun ω : ℕ → Episode S T =>
      pathIncrement S T (X ω) (ω n) i) 2 (streamMeasure S T C) :=
    PathEstimates.frozen_increment_memLp_two_of_past_table S T
      (episodeLaw S T C C.mu) n i X hXmeas hX2 hLen hRet
  have hRow : MemLp (fun ω : ℕ → Episode S T =>
      ∑ j, C.Q i j * X ω j) 2 (streamMeasure S T C) := by
    have hsum := MeasureTheory.memLp_finsetSum Finset.univ
      (f := fun (j : S) (ω : ℕ → Episode S T) => C.Q i j * X ω j)
      (fun j _ => (hcoord j).const_mul (C.Q i j))
    simpa using hsum
  have hAdd : MemLp (fun ω : ℕ → Episode S T =>
      (∑ j, C.Q i j * X ω j) + meanReward S T C i) 2
      (streamMeasure S T C) :=
    hRow.add (MeasureTheory.memLp_const _)
  have hSub : MemLp (fun ω : ℕ → Episode S T =>
      ((∑ j, C.Q i j * X ω j) + meanReward S T C i - X ω i)) 2
      (streamMeasure S T C) :=
    hAdd.sub (hcoord i)
  have hDrift : MemLp (fun ω : ℕ → Episode S T =>
      expectedVisits S T C i *
        ((∑ j, C.Q i j * X ω j) + meanReward S T C i - X ω i)) 2
      (streamMeasure S T C) :=
    hSub.const_mul (expectedVisits S T C i)
  have hEq : (fun ω : ℕ → Episode S T =>
      expectedIncrement S T C (X ω) i) =
      (fun ω : ℕ → Episode S T => expectedVisits S T C i *
        ((∑ j, C.Q i j * X ω j) + meanReward S T C i - X ω i)) := by
    funext ω
    exact mean_drift S T C h habs (X ω) i
  have hExp : MemLp (fun ω : ℕ → Episode S T =>
      expectedIncrement S T C (X ω) i) 2 (streamMeasure S T C) := by
    rw [hEq]
    exact hDrift
  have hCen : (fun ω : ℕ → Episode S T =>
      centeredNoise S T C (X ω) (ω n) i) =
      (fun ω : ℕ → Episode S T => pathIncrement S T (X ω) (ω n) i) -
        (fun ω : ℕ → Episode S T => expectedIncrement S T C (X ω) i) := by
    funext ω
    unfold centeredNoise
    rfl
  have hMem : MemLp (fun ω : ℕ → Episode S T =>
      centeredNoise S T C (X ω) (ω n) i) 2 (streamMeasure S T C) :=
    hObs.sub hExp
  simpa only [X] using hMem

/-- Pre-episode conditional centering of the actual centered path increment
at the prior table. -/
theorem condMean_zero (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu)
    (V₀ : S → ℝ) (a : ℕ → ℝ) (n : ℕ) (i : S) :
    (streamMeasure S T C)[fun ω =>
      centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) i |
      preEpisodeMeas S T n] =ᵐ[streamMeasure S T C] 0 := by
  classical
  let μ : Measure (Episode S T) := episodeLaw S T C C.mu
  let P : Measure (ℕ → Episode S T) := Measure.infinitePi (fun _ : ℕ => μ)
  have hμ : IsProbabilityMeasure μ :=
    episodeLaw_isProbability S T C h habs
  have hPinf : IsProbabilityMeasure P := inferInstance
  have hPeq : P = streamMeasure S T C := rfl
  let X : (ℕ → Episode S T) → S → ℝ :=
    fun ω j => tdIterate S T C V₀ a ω n j
  let Z : (ℕ → Episode S T) → ℝ :=
    fun ω => pathIncrement S T (X ω) (ω n) i
  let K : (ℕ → Episode S T) → ℝ :=
    P[Z | preEpisodeMeas S T n]
  have hXmeas : @Measurable _ _ (preEpisodeMeas S T n) _ X :=
    @Measurable.of_eval (ℕ → Episode S T) S (fun _ : S => ℝ)
      (preEpisodeMeas S T n) (fun _ => inferInstance) X
      (fun j => (tdIterate_premeas S T C h habs V₀ a n j).measurable)
  have hcoord : ∀ j : S, MemLp (fun ω : ℕ → Episode S T => X ω j) 2 P := by
    intro j
    have hj := tdIterate_memLp S T C h habs V₀ a n j
    rw [← hPeq] at hj
    simpa only [X] using hj
  have hX2 : MemLp X 2 P :=
    MeasureTheory.memLp_pi_iff.mpr hcoord
  have hLen : MemLp (fun e : Episode S T => (episodeLength S T e.1 : ℝ)) 2 μ :=
    episodeLength_memLp S T C h habs
  have hsupp : ∀ s, 0 < C.mu s → Accessible S T C s := by
    intro s hs
    exact ⟨0, fun _ => s, rfl, by simpa using hs⟩
  have hRet : MemLp (returnCoord S T) 2 μ :=
    PathEstimates.returnCoord_memLp_two_supported S T C h C.mu h.mu_nonneg hsupp
  have hZ2 : MemLp Z 2 P :=
    PathEstimates.frozen_increment_memLp_two_of_past_table S T μ n i X hXmeas
      hX2 hLen hRet
  have hZ1 : Integrable Z P := hZ2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hf : Measurable (fun p : (S → ℝ) × Episode S T => pathIncrement S T p.1 p.2 i) :=
    PathEstimates.measurable_joint_frozen_increment S T i
  have hfib : (fun ω => ∫ y, pathIncrement S T (X ω) y i ∂μ) =ᵐ[P] K :=
    PathEstimates.condExp_past_fresh_eq_integral S T (S → ℝ) μ n X hXmeas
      (fun p : (S → ℝ) × Episode S T => pathIncrement S T p.1 p.2 i) hf hZ1
  have hFiberEq : (fun ω : ℕ → Episode S T => ∫ y, pathIncrement S T (X ω) y i ∂μ) =
      (fun ω : ℕ → Episode S T => expectedIncrement S T C (X ω) i) := rfl
  rw [hFiberEq] at hfib
  have hCenAe : (fun ω : ℕ → Episode S T =>
      centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) i) =ᵐ[P] (Z - K) := by
    have hsub : Z - (fun ω => expectedIncrement S T C (X ω) i) =ᵐ[P] (Z - K) :=
      Filter.EventuallyEq.sub Filter.EventuallyEq.rfl hfib
    have hrewrite : (fun ω : ℕ → Episode S T =>
        centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) i) =
        Z - (fun ω => expectedIncrement S T C (X ω) i) := by
      funext ω
      rfl
    rw [hrewrite]
    exact hsub
  have hCong : P[fun ω => centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) i |
      preEpisodeMeas S T n] =ᵐ[P] P[Z - K | preEpisodeMeas S T n] :=
    MeasureTheory.condExp_congr_ae hCenAe
  have hKint : Integrable K P := MeasureTheory.integrable_condExp
  have hSub : P[Z - K | preEpisodeMeas S T n] =ᵐ[P]
      P[Z | preEpisodeMeas S T n] - P[K | preEpisodeMeas S T n] :=
    MeasureTheory.condExp_sub hZ1 hKint (preEpisodeMeas S T n)
  have hlePast : preEpisodeMeas S T n ≤ MeasurableSpace.pi := by
    apply iSup_le
    intro ⟨k, hk⟩
    have heval : Measurable ((fun ω : ℕ → Episode S T => ω (k : ℕ)) :
        (ℕ → Episode S T) → Episode S T) :=
      measurable_pi_apply (k : ℕ)
    exact heval.comap_le
  have hIdem : P[K | preEpisodeMeas S T n] =ᵐ[P] K :=
    MeasureTheory.condExp_condExp_of_le (le_rfl) hlePast
  have hKK : P[Z | preEpisodeMeas S T n] =ᵐ[P] K := Filter.EventuallyEq.rfl
  have hgoal : P[fun ω => centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) i |
      preEpisodeMeas S T n] =ᵐ[P] (K - K) := by
    have h1 := Filter.EventuallyEq.trans hCong hSub
    have h2 : (P[Z | preEpisodeMeas S T n] - P[K | preEpisodeMeas S T n]) =ᵐ[P]
        (K - K) :=
      Filter.EventuallyEq.sub hKK hIdem
    exact Filter.EventuallyEq.trans h1 h2
  have hzero : (K - K : (ℕ → Episode S T) → ℝ) = 0 := sub_self K
  rw [hzero] at hgoal
  simpa only [hPeq] using hgoal

/-- Uniform pre-episode conditional second-moment envelope from the length
bound: deterministic nonnegative `A, B` from the fixed chain and terminal
laws bound the conditional second moment by `A + B * ‖current table‖ ^ 2`. -/
theorem condSq_envelope (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (V₀ : S → ℝ) (a : ℕ → ℝ) (n : ℕ) (i : S),
        Accessible S T C i →
        (streamMeasure S T C)[fun ω =>
          (centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) i) ^ 2 |
          preEpisodeMeas S T n] ≤ᵐ[streamMeasure S T C]
          fun ω => A + B * ‖tdIterate S T C V₀ a ω n‖ ^ 2 := by
  classical
  let μ : Measure (Episode S T) := episodeLaw S T C C.mu
  have hμ : IsProbabilityMeasure μ :=
    episodeLaw_isProbability S T C h habs
  set A : ℝ := 2 * ∫ e, (returnCoord S T e) ^ 2 ∂μ with hA
  set B : ℝ := 8 * ∫ e, (episodeLength S T e.1 : ℝ) ^ 2 ∂μ with hB
  have hAnn : 0 ≤ ∫ e, (returnCoord S T e) ^ 2 ∂μ :=
    integral_nonneg fun e => sq_nonneg _
  have hBnn : 0 ≤ ∫ e, (episodeLength S T e.1 : ℝ) ^ 2 ∂μ :=
    integral_nonneg fun e => sq_nonneg _
  refine ⟨A, B, mul_nonneg (by norm_num) hAnn, mul_nonneg (by norm_num) hBnn, ?_⟩
  intro V₀ a n i hi
  let P : Measure (ℕ → Episode S T) := Measure.infinitePi (fun _ : ℕ => μ)
  have hPinf : IsProbabilityMeasure P := inferInstance
  have hPeq : P = streamMeasure S T C := rfl
  let X : (ℕ → Episode S T) → S → ℝ :=
    fun ω j => tdIterate S T C V₀ a ω n j
  have hXmeas : @Measurable _ _ (preEpisodeMeas S T n) _ X :=
    @Measurable.of_eval (ℕ → Episode S T) S (fun _ : S => ℝ)
      (preEpisodeMeas S T n) (fun _ => inferInstance) X
      (fun j => (tdIterate_premeas S T C h habs V₀ a n j).measurable)
  have hLen : MemLp (fun e : Episode S T => (episodeLength S T e.1 : ℝ)) 2 μ :=
    episodeLength_memLp S T C h habs
  have hsupp : ∀ s, 0 < C.mu s → Accessible S T C s := by
    intro s hs
    exact ⟨0, fun _ => s, rfl, by simpa using hs⟩
  have hRet : MemLp (returnCoord S T) 2 μ :=
    PathEstimates.returnCoord_memLp_two_supported S T C h C.mu h.mu_nonneg hsupp
  let F : (S → ℝ) × Episode S T → ℝ :=
    fun p => (pathIncrement S T p.1 p.2 i - ∫ y, pathIncrement S T p.1 y i ∂μ) ^ 2
  have hFiberEq : ∀ v : S → ℝ,
      (∫ y, pathIncrement S T v y i ∂μ) = expectedIncrement S T C v i := fun v => rfl
  have hExpMeas : Measurable (fun v : S → ℝ => expectedIncrement S T C v i) := by
    have hEq : (fun v : S → ℝ => expectedIncrement S T C v i) =
        (fun v : S → ℝ => expectedVisits S T C i *
          ((∑ j, C.Q i j * v j) + meanReward S T C i - v i)) := by
      funext v
      exact mean_drift S T C h habs v i
    rw [hEq]
    exact measurable_const.mul
      (((Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)).add
        measurable_const).sub (measurable_pi_apply i))
  have hJointExp : Measurable (fun p : (S → ℝ) × Episode S T =>
      expectedIncrement S T C p.1 i) :=
    hExpMeas.comp measurable_fst
  have hGjoint : Measurable (fun p : (S → ℝ) × Episode S T =>
      pathIncrement S T p.1 p.2 i) :=
    PathEstimates.measurable_joint_frozen_increment S T i
  have hf : Measurable F := by
    have hEq : F = (fun p : (S → ℝ) × Episode S T =>
        (pathIncrement S T p.1 p.2 i - expectedIncrement S T C p.1 i) ^ 2) := by
      funext p
      simp only [F]
      rw [hFiberEq p.1]
    rw [hEq]
    exact (hGjoint.sub hJointExp).pow_const 2
  have hNoise : MemLp (fun ω : ℕ → Episode S T =>
      centeredNoise S T C (X ω) (ω n) i) 2 P := by
    rw [hPeq]
    have hbase := noise_memLp S T C h habs V₀ a n i hi
    simpa only [X] using hbase
  have hSqId : (fun ω : ℕ → Episode S T => F (X ω, ω n)) =
      (fun ω : ℕ → Episode S T =>
        (centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) i) ^ 2) := by
    funext ω
    simp only [F, X]
    unfold centeredNoise
    rw [hFiberEq (fun j => tdIterate S T C V₀ a ω n j)]
  have hInt : Integrable (fun ω : ℕ → Episode S T => F (X ω, ω n)) P := by
    rw [hSqId]
    exact hNoise.integrable_sq
  have hfib : (fun ω : ℕ → Episode S T => ∫ e, F (X ω, e) ∂μ) =ᵐ[P]
      P[fun ω : ℕ → Episode S T => F (X ω, ω n) | preEpisodeMeas S T n] :=
    PathEstimates.condExp_past_fresh_eq_integral S T (S → ℝ) μ n X hXmeas F hf hInt
  have hCong : P[fun ω : ℕ → Episode S T =>
      (centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) i) ^ 2 |
      preEpisodeMeas S T n] =ᵐ[P]
      P[fun ω : ℕ → Episode S T => F (X ω, ω n) | preEpisodeMeas S T n] := by
    have hAe : (fun ω : ℕ → Episode S T =>
        (centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) i) ^ 2) =ᵐ[P]
        (fun ω : ℕ → Episode S T => F (X ω, ω n)) := by
      rw [← hSqId]
    exact MeasureTheory.condExp_congr_ae hAe
  have hCE : P[fun ω : ℕ → Episode S T =>
      (centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) i) ^ 2 |
      preEpisodeMeas S T n] =ᵐ[P]
      (fun ω : ℕ → Episode S T => ∫ e, F (X ω, e) ∂μ) :=
    Filter.EventuallyEq.trans hCong hfib.symm
  have hbound : ∀ ω : ℕ → Episode S T,
      (∫ e, F (X ω, e) ∂μ) ≤ A + B * ‖X ω‖ ^ 2 := by
    intro ω
    have hAe : AEMeasurable (fun e : Episode S T =>
        pathIncrement S T (X ω) e i) μ := by
      have h0 := PathEstimates.measurable_pathIncrement_sub_visits S T (X ω) i (0 : ℝ)
      have hmeas : Measurable (fun e : Episode S T =>
          pathIncrement S T (X ω) e i) := by
        simpa using h0
      exact hmeas.aemeasurable
    have hVarEq : (∫ e, F (X ω, e) ∂μ) =
        ProbabilityTheory.variance (fun e => pathIncrement S T (X ω) e i) μ := by
      simp only [F]
      rw [ProbabilityTheory.variance_eq_integral
        (X := fun e => pathIncrement S T (X ω) e i) (μ := μ) hAe]
    rw [hVarEq]
    have hle := PathEstimates.variance_frozen_increment_le S T (X ω) i μ hLen hRet
    calc ProbabilityTheory.variance (fun e => pathIncrement S T (X ω) e i) μ
        ≤ _ := hle
      _ = A + B * ‖X ω‖ ^ 2 := by
        simp only [hA, hB]
        ring
  have hPbound : P[fun ω : ℕ → Episode S T =>
      (centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) i) ^ 2 |
      preEpisodeMeas S T n] ≤ᵐ[P]
      fun ω : ℕ → Episode S T => A + B * ‖X ω‖ ^ 2 := by
    filter_upwards [hCE] with ω hω
    exact hω.le.trans (hbound ω)
  simpa only [hPeq, X] using hPbound

/-- Rescaling contraction on the accessible subtype in the genuine weighted
maximum norm: for some `η > 0` with `η * d i ≤ 1` on accessible `i`, positive
weights `w` and `0 ≤ β < 1`, the rescaled mean map contracts toward the true
value on accessible coordinates. -/
theorem rescaled_contraction [DecidableEq S] (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu) :
    ∃ eta : ℝ, ∃ w : S → ℝ, ∃ beta : ℝ,
      0 < eta ∧ (∀ a : { i // Accessible S T C i }, 0 < w a) ∧
      0 ≤ beta ∧ beta < 1 ∧
      (∀ i : { i // Accessible S T C i },
        eta * expectedVisits S T C i ≤ 1) ∧
      (∀ y : S → ℝ, weightedMaxNorm (fun a : { i // Accessible S T C i } => w a)
        (fun a => rescaledMeanMap S T C eta y a - trueValue S T C a) ≤
        beta * weightedMaxNorm (fun a : { i // Accessible S T C i } => w a)
          (fun a => y a - trueValue S T C a)) := by
  classical
  set R : Finset S := Finset.univ.filter (Accessible S T C) with hR
  set P : Matrix S S ℝ := transitionMatrix (sspMDP S T C) (fun _ => ()) with hP
  have hPQ : ∀ s j, P s j = C.Q s j := fun s j => rfl
  have hdecay : ∀ i ∈ R,
      Filter.Tendsto (fun k : ℕ => ∑ j, (((P ^ k) i j))) Filter.atTop (nhds 0) := by
    intro i hi
    have hiA : Accessible S T C i := (Finset.mem_filter.mp hi).2
    exact PathEstimates.row_mass_tendsto_zero_of_accessible S T C h habs
      (sspMDP_substochastic S T C h) i hiA
  obtain ⟨w, hw_pos, hstrict⟩ :=
    PathEstimates.exists_positive_green_weight_of_row_decay P R
      (fun i j => by rw [hPQ i j]; exact h.Q_nonneg i j) hdecay
  set qw : S → ℝ := fun s => ∑ j, C.Q s j * w j with hqw
  have hqw_lt : ∀ i ∈ R, qw i < w i := by
    intro i hi
    have hst := hstrict i hi
    have heq : qw i = ∑ j, P i j * w j := by
      simp only [hqw]
      apply Finset.sum_congr rfl
      intro j _
      rw [hPQ]
    rw [heq]
    exact hst
  set Sabs : ℝ := ∑ j, |expectedVisits S T C j| with hSabs
  have hSabs_nn : 0 ≤ Sabs := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  set eta : ℝ := 1 / (1 + Sabs) with heta
  have hdenom_pos : 0 < 1 + Sabs := by linarith
  have heta_pos : 0 < eta := by simp [heta, hdenom_pos]
  have heta_le : ∀ i : { i // Accessible S T C i }, eta * expectedVisits S T C i ≤ 1 := by
    intro a
    have hpos : 0 < expectedVisits S T C a := expectedVisits_pos S T C h habs a a.2
    have hle : expectedVisits S T C a ≤ Sabs := by
      change expectedVisits S T C a ≤ ∑ j, |expectedVisits S T C j|
      calc expectedVisits S T C a ≤ |expectedVisits S T C a| := le_abs_self _
        _ ≤ ∑ j, |expectedVisits S T C j| :=
          Finset.single_le_sum (s := (Finset.univ : Finset S))
            (f := fun j : S => |expectedVisits S T C j|)
            (fun j _ => abs_nonneg (expectedVisits S T C j))
            (Finset.mem_univ (a : S))
    simp only [heta]
    rw [div_mul_eq_mul_div, one_mul, div_le_one hdenom_pos]
    linarith
  set theta : S → ℝ := fun i => eta * expectedVisits S T C i with htheta
  have htheta_pos : ∀ i ∈ R, 0 < theta i := by
    intro i hi
    have hiA : Accessible S T C i := (Finset.mem_filter.mp hi).2
    change 0 < eta * expectedVisits S T C i
    exact mul_pos heta_pos (expectedVisits_pos S T C h habs i hiA)
  set gam : S → ℝ := fun i => ((1 - theta i) * w i + theta i * qw i) / w i with hgam
  have hgam_lt : ∀ i ∈ R, gam i < 1 := by
    intro i hi
    change ((1 - theta i) * w i + theta i * qw i) / w i < 1
    have hwi : 0 < w i := hw_pos i
    rw [div_lt_one hwi]
    have : (1 - theta i) * w i + theta i * qw i = w i - theta i * (w i - qw i) := by ring
    rw [this]
    exact sub_lt_self _ (mul_pos (htheta_pos i hi) (sub_pos.mpr (hqw_lt i hi)))
  set L : Finset ℝ := insert 0 (R.image gam) with hL
  have hLne : L.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  set beta : ℝ := L.max' hLne with hbeta
  have hbeta_nn : 0 ≤ beta := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hbeta_lt : beta < 1 := by
    have hmem := Finset.max'_mem L hLne
    change L.max' hLne < 1
    have : ∀ x ∈ L, x < 1 := by
      intro x hx
      simp only [hL, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | ⟨i, hi, rfl⟩
      · norm_num
      · exact hgam_lt i hi
    exact this _ hmem
  have hgam_le : ∀ i ∈ R, gam i ≤ beta := by
    intro i hi
    change gam i ≤ L.max' hLne
    apply Finset.le_max'
    simp only [hL, Finset.mem_insert, Finset.mem_image]
    exact Or.inr ⟨i, hi, rfl⟩
  refine ⟨eta, w, beta, heta_pos, fun a => hw_pos a, hbeta_nn, hbeta_lt, heta_le, ?_⟩
  intro y
  set V : S → ℝ := trueValue S T C with hV
  set e : S → ℝ := fun s => y s - V s with he
  set M : ℝ := weightedMaxNorm (fun a : { i // Accessible S T C i } => w a)
    (fun a => e a) with hM
  have hM_nn : 0 ≤ M :=
    weightedMaxNorm_nonneg (fun a : { i // Accessible S T C i } => hw_pos (a : S)) _
  have hbound : ∀ a : { i // Accessible S T C i }, |e a| ≤ w a * M := by
    intro a
    simpa only [hM] using abs_le_mul_weightedMaxNorm
      (fun b : { i // Accessible S T C i } => hw_pos (b : S))
      (fun b : { i // Accessible S T C i } => e (b : S)) a
  have hF : ∀ i : { i // Accessible S T C i },
      rescaledMeanMap S T C eta y i - V i
        = (1 - theta i) * e i + theta i * (∑ j, C.Q i j * e j) := by
    intro a
    have hbell : V a = meanReward S T C a + ∑ j, C.Q a j * V j :=
      trueValue_bellman S T C h habs a a.2
    have hexp : (∑ j, C.Q (a : S) j * (y j - V j))
        = (∑ j, C.Q (a : S) j * y j) - ∑ j, C.Q (a : S) j * V j := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have hrew : meanReward S T C (a : S) = V (a : S) - (∑ j, C.Q (a : S) j * V j) := by
      linarith
    change rescaledMeanMap S T C eta y (a : S) - V (a : S) = _
    simp only [rescaledMeanMap, he, htheta]
    rw [hrew, hexp]
    ring
  apply weightedMaxNorm_le (fun a : { i // Accessible S T C i } => hw_pos (a : S))
    (mul_nonneg hbeta_nn hM_nn)
  intro a
  rw [hF a]
  have hiR : (a : S) ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
  have hwi : 0 < w (a : S) := hw_pos _
  have hth_nn : 0 ≤ theta (a : S) := le_of_lt (htheta_pos _ hiR)
  have h1th_nn : 0 ≤ 1 - theta (a : S) := sub_nonneg.mpr (heta_le a)
  have hQe : |∑ j, C.Q (a : S) j * e j| ≤ qw (a : S) * M := by
    change |∑ j, C.Q _ j * e j| ≤ (∑ j, C.Q _ j * w j) * M
    calc |∑ j, C.Q (a : S) j * e j| ≤ ∑ j, |C.Q (a : S) j * e j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, C.Q (a : S) j * |e j| := by
          apply Finset.sum_congr rfl
          intro j _
          rw [abs_mul, abs_of_nonneg (h.Q_nonneg _ _)]
      _ ≤ ∑ j, C.Q (a : S) j * (w j * M) := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hQ : 0 < C.Q (a : S) j
          · have hj : Accessible S T C j :=
              PathEstimates.accessible_of_pos_transition S T C a j a.2 hQ
            have hbj := hbound ⟨j, hj⟩
            change C.Q _ j * |e j| ≤ C.Q _ j * (w j * M)
            exact mul_le_mul_of_nonneg_left hbj (le_of_lt hQ)
          · have hQ0 : C.Q (a : S) j = 0 :=
              le_antisymm (not_lt.mp hQ) (h.Q_nonneg _ _)
            simp [hQ0]
      _ = (∑ j, C.Q (a : S) j * w j) * M := by
          simp only [Finset.sum_mul, mul_assoc]
  calc |(1 - theta (a : S)) * e a + theta (a : S) * (∑ j, C.Q (a : S) j * e j)|
      ≤ |1 - theta (a : S)| * |e a| + |theta (a : S)| * |∑ j, C.Q (a : S) j * e j| := by
        calc |(1 - theta (a : S)) * e a + theta (a : S) * (∑ j, C.Q (a : S) j * e j)|
            ≤ |(1 - theta (a : S)) * e a| + |theta (a : S) * (∑ j, C.Q (a : S) j * e j)| :=
              abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul]
    _ = (1 - theta (a : S)) * |e a| + theta (a : S) * |∑ j, C.Q (a : S) j * e j| := by
        rw [abs_of_nonneg h1th_nn, abs_of_nonneg hth_nn]
    _ ≤ (1 - theta (a : S)) * (w (a : S) * M) + theta (a : S) * (qw (a : S) * M) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hbound a) h1th_nn)
          (mul_le_mul_of_nonneg_left hQe hth_nn)
    _ = ((1 - theta (a : S)) * w (a : S) + theta (a : S) * qw (a : S)) * M := by ring
    _ ≤ w (a : S) * (beta * M) := by
        have hgi := hgam_le _ hiR
        change ((1 - theta _) * w _ + theta _ * qw _) * M ≤ w _ * (beta * M)
        have hgam_eq : ((1 - theta (a : S)) * w (a : S) + theta (a : S) * qw (a : S))
            = gam (a : S) * w (a : S) := by
          change _ = (((1 - theta _) * w _ + theta _ * qw _) / w _) * w _
          rw [div_mul_cancel₀ _ (ne_of_gt hwi)]
        rw [hgam_eq]
        have h1 : gam (a : S) * w (a : S) * M ≤ beta * w (a : S) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgi (le_of_lt hwi)) hM_nn
        calc gam (a : S) * w (a : S) * M ≤ beta * w (a : S) * M := h1
          _ = w (a : S) * (beta * M) := by ring

/-- Main theorem: raw full-episode TD(0), Dayan-Sejnowski eqs. (1)-(3), (5),
(6). For every finite deterministic initial table and deterministic rates
`0 < a n < 1` with divergent sum and summable squares, the concrete
iterates on the fresh independent stream converge almost surely at every
accessible coordinate to the true expected terminal return. -/
theorem ae_tendsto_trueValue [DecidableEq S] (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu)
    (V₀ : S → ℝ) (a : ℕ → ℝ)
    (ha01 : ∀ n, a n ∈ Set.Ioo (0 : ℝ) 1)
    (ha_div : Tendsto (fun n => ∑ t ∈ Finset.range n, a t) atTop atTop)
    (ha_sq : Summable (fun n => (a n) ^ 2)) :
    ∀ᵐ ω ∂streamMeasure S T C, ∀ i, Accessible S T C i →
      Tendsto (fun n => tdIterate S T C V₀ a ω n i) atTop
        (𝓝 (trueValue S T C i)) := by
  have ha_pos : ∀ t, 0 < a t := fun t => (ha01 t).1
  obtain ⟨A, B, hA, hB, hbound⟩ := condSq_envelope S T C h habs
  exact AccessibleStream.ae_tendsto_of_full_table_estimates
    S T C h habs V₀ a ha_pos ha_div ha_sq
    (episodeLaw_isProbability S T C h habs)
    (fun n i => tdIterate_premeas S T C h habs V₀ a n i)
    (fun v i => mean_drift S T C h habs v i)
    (fun n i hi => noise_memLp S T C h habs V₀ a n i hi)
    (fun n i => condMean_zero S T C h habs V₀ a n i)
    ⟨A, B, hA, hB, fun n i hi => hbound V₀ a n i hi⟩
    (rescaled_contraction S T C h habs)

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD
