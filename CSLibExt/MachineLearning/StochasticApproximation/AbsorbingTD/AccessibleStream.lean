/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.ReachablePaths
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.RescaledSynchronous
/-!
accessible-state almost-sure convergence helper.

This module proves simultaneous almost-sure coordinate convergence of the
actual full-table TD iterate to the actual true value at every accessible
state, from full-table adaptedness, mean-drift, noise, square-envelope and
radial-contraction estimates stated in terms of the actual trajectory
definitions. All proof details are local to the single theorem below.
-/
@[expose] public section
namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.AccessibleStream
open MeasureTheory Filter Topology Finset
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.Algorithms.Lean.MarkovDecision

/-- Simultaneous almost-sure convergence of the actual TD iterate to the
actual true value at every accessible state, from full-table estimates. -/
theorem ae_tendsto_of_full_table_estimates
    (S T : Type*) [Fintype S] [Fintype T] [DecidableEq S]
    (C : ChainData S T) (h : IsAbsorbingModel S T C)
    (_habs : IsAbsorbing S C.Q C.mu)
    (V₀ : S → ℝ) (a : ℕ → ℝ)
    (ha_pos : ∀ t, 0 < a t)
    (ha_sum : Tendsto (fun n => ∑ t ∈ Finset.range n, a t) atTop atTop)
    (ha_sq : Summable fun t => a t ^ 2)
    (hprob : IsProbabilityMeasure (episodeLaw S T C C.mu))
    (hadapt : ∀ (n : ℕ) (i : S),
      StronglyMeasurable[preEpisodeMeas S T n]
        (fun ω : ℕ → Episode S T => tdIterate S T C V₀ a ω n i))
    (hmean : ∀ (v : S → ℝ) (i : S),
      expectedIncrement S T C v i =
        expectedVisits S T C i *
          ((∑ s', C.Q i s' * v s') + meanReward S T C i - v i))
    (hmem : ∀ (n : ℕ) (i : S), Accessible S T C i →
      MemLp (fun ω : ℕ → Episode S T =>
        centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) i) 2
        (streamMeasure S T C))
    (hzero : ∀ (n : ℕ) (i : S),
      (streamMeasure S T C)[fun ω : ℕ → Episode S T =>
        centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) i |
        preEpisodeMeas S T n] =ᵐ[streamMeasure S T C] 0)
    (hsq : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (n : ℕ) (i : S), Accessible S T C i →
        (streamMeasure S T C)[fun ω : ℕ → Episode S T =>
          (centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) i) ^ 2 |
          preEpisodeMeas S T n] ≤ᵐ[streamMeasure S T C]
          fun ω => A + B * ‖tdIterate S T C V₀ a ω n‖ ^ 2)
    (hcontract : ∃ eta : ℝ, ∃ w : S → ℝ, ∃ beta : ℝ,
      0 < eta ∧ (∀ q : { i // Accessible S T C i }, 0 < w q) ∧
      0 ≤ beta ∧ beta < 1 ∧
      (∀ q : { i // Accessible S T C i },
        eta * expectedVisits S T C q ≤ 1) ∧
      (∀ y : S → ℝ, weightedMaxNorm (fun q : { i // Accessible S T C i } => w q)
        (fun q => rescaledMeanMap S T C eta y q - trueValue S T C q) ≤
        beta * weightedMaxNorm (fun q : { i // Accessible S T C i } => w q)
          (fun q => y q - trueValue S T C q))) :
    ∀ᵐ ω ∂streamMeasure S T C, ∀ (i : S) (_ : Accessible S T C i),
      Tendsto (fun n => tdIterate S T C V₀ a ω n i) atTop
        (nhds (trueValue S T C i)) := by
  classical
  obtain ⟨A, B, hA, hB, hsqB⟩ := hsq
  obtain ⟨eta, w, beta, heta, hw, hbeta0, hbeta1, hetaV, hcontractB⟩ := hcontract
  have hstream : IsProbabilityMeasure (streamMeasure S T C) := by
    unfold streamMeasure
    infer_instance
  let I : Type _ := { i : S // Accessible S T C i }
  let extend : (I → ℝ) → (S → ℝ) := fun y s =>
    if hs : Accessible S T C s then y ⟨s, hs⟩ else 0
  have hextend_eval : ∀ (y : I → ℝ) (q : I), extend y (q : S) = y q := by
    intro y q
    cases q with
    | mk val proof =>
      simp [extend, proof]
  have hQvanish : ∀ (q : I) (j : S), ¬ Accessible S T C j → C.Q (q : S) j = 0 := by
    intro q j hj
    apply le_antisymm _ (h.Q_nonneg _ _)
    apply le_of_not_gt
    intro hpos
    exact hj (PathEstimates.accessible_of_pos_transition S T C (q : S) j q.2 hpos)
  have hext_meas : ∀ (s : S), Measurable (fun y : I → ℝ => extend y s) := by
    intro s
    by_cases hs : Accessible S T C s
    · have heq : (fun y : I → ℝ => extend y s) = fun y => y ⟨s, hs⟩ := by
        funext y
        simp [extend, hs]
      rw [heq]
      exact measurable_pi_apply _
    · have heq : (fun y : I → ℝ => extend y s) = fun _ => (0 : ℝ) := by
        funext y
        simp [extend, hs]
      rw [heq]
      exact measurable_const
  let F : (I → ℝ) → (I → ℝ) := fun y q =>
    rescaledMeanMap S T C eta (extend y) (q : S)
  have hFmeas : Measurable F := by
    apply Measurable.of_eval
    intro q
    simp only [F]
    unfold rescaledMeanMap
    have hsum : Measurable (fun y : I → ℝ => ∑ s' : S, C.Q (q : S) s' * extend y s') :=
      Finset.measurable_sum _ (fun s' _ => measurable_const.mul (hext_meas s'))
    have hres : Measurable (fun y : I → ℝ =>
        (∑ s' : S, C.Q (q : S) s' * extend y s') + meanReward S T C (q : S) -
          extend y (q : S)) :=
      ((hsum.add measurable_const).sub (hext_meas (q : S)))
    have hscaled : Measurable (fun y : I → ℝ =>
        (eta * expectedVisits S T C (q : S)) *
          (((∑ s' : S, C.Q (q : S) s' * extend y s') + meanReward S T C (q : S)) -
            extend y (q : S))) :=
      measurable_const.mul hres
    exact (hext_meas (q : S)).add hscaled
  have hFcontract : ∀ y : I → ℝ,
      weightedMaxNorm (fun q : I => w q) (F y - fun q : I => trueValue S T C (q : S)) ≤
        beta * weightedMaxNorm (fun q : I => w q)
          (y - fun q : I => trueValue S T C (q : S)) := by
    intro y
    have hbase := hcontractB (extend y)
    simp only [hextend_eval] at hbase
    change weightedMaxNorm (fun q : I => w q)
        (fun q : I => rescaledMeanMap S T C eta (extend y) (q : S) -
          trueValue S T C (q : S)) ≤
        beta * weightedMaxNorm (fun q : I => w q)
          (fun q : I => y q - trueValue S T C (q : S))
    exact hbase
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Episode S T)) :=
    { seq := preEpisodeMeas S T
      mono' := by
        intro i j hij
        apply iSup_le
        intro k
        let j' : Fin j := ⟨k.val, Nat.lt_of_lt_of_le k.isLt hij⟩
        exact le_trans (le_refl _) (le_iSup
          (fun a : Fin j => MeasurableSpace.comap
            (fun ω : ℕ → Episode S T => ω (a : ℕ)) inferInstance) j')
      le' := by
        intro n
        apply iSup_le
        intro k
        exact (measurable_pi_apply k.val).comap_le }
  let x : ℕ → (ℕ → Episode S T) → I → ℝ := fun n ω q =>
    tdIterate S T C V₀ a ω n (q : S)
  let xiv : I → ℕ → (ℕ → Episode S T) → ℝ := fun q n ω =>
    centeredNoise S T C (tdIterate S T C V₀ a ω n) (ω n) (q : S)
  have hx_adapt : ∀ t, StronglyMeasurable[ℱ t] (x t) := by
    intro t
    have hmeas : @Measurable _ _ (preEpisodeMeas S T t) _ (x t) :=
      @Measurable.of_eval (ℕ → Episode S T) I (fun _ : I => ℝ)
        (preEpisodeMeas S T t) (fun _ => inferInstance) (x t)
        (fun q => (hadapt t (q : S)).measurable)
    exact hmeas.stronglyMeasurable
  have hpath_eq : ∀ (n : ℕ) (ω : ℕ → Episode S T) (i : S),
      pathIncrement S T (tdIterate S T C V₀ a ω n) (ω n) i =
        (tdIterate S T C V₀ a ω (n + 1) i - tdIterate S T C V₀ a ω n i) /
          a n := by
    intro n ω i
    have hrec0 : tdIterate S T C V₀ a ω (n + 1) i =
        tdIterate S T C V₀ a ω n i +
          a n * pathIncrement S T (tdIterate S T C V₀ a ω n) (ω n) i := rfl
    have hne : a n ≠ 0 := ne_of_gt (ha_pos n)
    rw [eq_div_iff hne]
    rw [hrec0]
    ring
  have hxi_meas : ∀ (q : I) (t : ℕ), StronglyMeasurable[ℱ (t + 1)] (xiv q t) := by
    intro q t
    have hV : StronglyMeasurable[ℱ (t + 1)] (fun ω : ℕ → Episode S T =>
        tdIterate S T C V₀ a ω (t + 1) (q : S)) :=
      (hadapt (t + 1) (q : S)).mono (le_refl _)
    have hVn : StronglyMeasurable[ℱ (t + 1)]
        (fun ω : ℕ → Episode S T => tdIterate S T C V₀ a ω t (q : S)) :=
      (hadapt t (q : S)).mono (ℱ.mono (Nat.le_succ t))
    have hdiff : StronglyMeasurable[ℱ (t + 1)]
        (fun ω : ℕ → Episode S T =>
          (tdIterate S T C V₀ a ω (t + 1) (q : S) -
            tdIterate S T C V₀ a ω t (q : S)) / a t) :=
      ((hV.measurable.sub hVn.measurable).div measurable_const).stronglyMeasurable
    have hexp : StronglyMeasurable[ℱ t]
        (fun ω : ℕ → Episode S T =>
          expectedIncrement S T C (tdIterate S T C V₀ a ω t) (q : S)) := by
      have hfun : (fun ω : ℕ → Episode S T =>
          expectedIncrement S T C (tdIterate S T C V₀ a ω t) (q : S)) =
          fun ω => expectedVisits S T C (q : S) *
            ((∑ s', C.Q (q : S) s' * tdIterate S T C V₀ a ω t s') +
              meanReward S T C (q : S) - tdIterate S T C V₀ a ω t (q : S)) := by
        funext ω
        simp only [hmean]
      rw [hfun]
      apply Measurable.stronglyMeasurable
      have hsum : Measurable[preEpisodeMeas S T t]
          (fun ω : ℕ → Episode S T =>
            ∑ s' : S, C.Q (q : S) s' * tdIterate S T C V₀ a ω t s') :=
        Finset.measurable_sum _ (fun j _ =>
          measurable_const.mul ((hadapt t j).measurable))
      have hres : Measurable[preEpisodeMeas S T t]
          (fun ω : ℕ → Episode S T =>
            (∑ s' : S, C.Q (q : S) s' * tdIterate S T C V₀ a ω t s') +
              meanReward S T C (q : S) - tdIterate S T C V₀ a ω t (q : S)) :=
        ((hsum.add measurable_const).sub ((hadapt t (q : S)).measurable))
      exact measurable_const.mul hres
    have hexp1 : StronglyMeasurable[ℱ (t + 1)]
        (fun ω : ℕ → Episode S T =>
          expectedIncrement S T C (tdIterate S T C V₀ a ω t) (q : S)) :=
      hexp.mono (ℱ.mono (Nat.le_succ t))
    have hpath : StronglyMeasurable[ℱ (t + 1)]
        (fun ω : ℕ → Episode S T =>
          pathIncrement S T (tdIterate S T C V₀ a ω t) (ω t) (q : S)) := by
      have hpe : (fun ω : ℕ → Episode S T =>
          pathIncrement S T (tdIterate S T C V₀ a ω t) (ω t) (q : S)) =
          fun ω => (tdIterate S T C V₀ a ω (t + 1) (q : S) -
            tdIterate S T C V₀ a ω t (q : S)) / a t := by
        funext ω
        exact hpath_eq t ω (q : S)
      rw [hpe]
      exact hdiff
    have hxiv_eq : xiv q t = fun ω =>
        pathIncrement S T (tdIterate S T C V₀ a ω t) (ω t) (q : S) -
          expectedIncrement S T C (tdIterate S T C V₀ a ω t) (q : S) := by
      rfl
    rw [hxiv_eq]
    exact hpath.sub hexp1
  have hxi_mem : ∀ (q : I) (t : ℕ), MemLp (xiv q t) 2 (streamMeasure S T C) :=
    fun q t => hmem t (q : S) q.2
  have hxi_mean : ∀ (q : I) (t : ℕ),
      (streamMeasure S T C)[xiv q t | ℱ t] =ᵐ[streamMeasure S T C] 0 :=
    fun q t => hzero t (q : S)
  have hae_access : ∀ᵐ ω ∂streamMeasure S T C, ∀ n : ℕ,
      ∀ j : Fin ((ω n).1.1 + 1), Accessible S T C ((ω n).1.2.1 j) := by
    have hsupp : ∀ s, 0 < C.mu s → Accessible S T C s := by
      intro s hs
      exact ⟨0, fun _ => s, rfl, by simpa using hs⟩
    have hall := PathEstimates.ae_all_states_accessible S T C C.mu hsupp
    have htrans : ∀ n : ℕ, ∀ᵐ ω ∂streamMeasure S T C,
        ∀ j : Fin ((ω n).1.1 + 1), Accessible S T C ((ω n).1.2.1 j) := by
      intro n
      have hmap : Measure.map (fun ω : ℕ → Episode S T => ω n)
          (streamMeasure S T C) = episodeLaw S T C C.mu := by
        have hpi := Measure.infinitePi_map_eval (fun _ : ℕ => episodeLaw S T C C.mu) n
        simpa [streamMeasure] using hpi
      have h1 : ∀ᵐ e ∂episodeLaw S T C C.mu,
          ∀ j : Fin (e.1.1 + 1), Accessible S T C (e.1.2.1 j) := hall
      rw [← hmap] at h1
      exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h1
    exact ae_all_iff.mpr htrans
  have hVbound : ∀ᵐ ω ∂streamMeasure S T C, ∀ n : ℕ,
      ‖tdIterate S T C V₀ a ω n‖ ^ 2 ≤ ‖V₀‖ ^ 2 + ‖x n ω‖ ^ 2 := by
    filter_upwards [hae_access] with ω hω n
    have hnepos : ∀ (k : ℕ) (z : Fin ((ω k).1.1 + 1)) (j : S),
        ¬ Accessible S T C j → (ω k).1.2.1 z ≠ j := by
      intro k z j hj hcon
      exact hj (hcon ▸ hω k z)
    have hco : ∀ j : S, Accessible S T C j →
        ‖tdIterate S T C V₀ a ω n j‖ ≤ ‖x n ω‖ := by
      intro j hj
      calc ‖tdIterate S T C V₀ a ω n j‖ = ‖x n ω ⟨j, hj⟩‖ := rfl
        _ ≤ ‖x n ω‖ := norm_le_pi_norm (x n ω) ⟨j, hj⟩
    have htrans_zero : ∀ j : S, ¬ Accessible S T C j →
        tdIterate S T C V₀ a ω n j = V₀ j := by
      intro j hj
      clear hco
      induction n with
      | zero => rfl
      | succ k ih =>
        simp only [tdIterate]
        have hpath0 : pathIncrement S T (tdIterate S T C V₀ a ω k) (ω k) j = 0 := by
          unfold pathIncrement
          have hsk : ∀ ℓ : Fin (ω k).1.1, (ω k).1.2.1 ℓ.castSucc ≠ j :=
            fun ℓ => hnepos k ℓ.castSucc j hj
          have hlast : (ω k).1.2.1 (Fin.last (ω k).1.1) ≠ j :=
            hnepos k (Fin.last (ω k).1.1) j hj
          simp [hsk, hlast]
        rw [hpath0, mul_zero, add_zero]
        exact ih
    have hle : ‖tdIterate S T C V₀ a ω n‖ ≤ max ‖V₀‖ ‖x n ω‖ := by
      rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg V₀) (le_max_left ‖V₀‖ ‖x n ω‖))]
      intro j
      by_cases hj : Accessible S T C j
      · exact le_trans (hco j hj) (le_max_right _ _)
      · rw [htrans_zero j hj]
        exact le_trans (norm_le_pi_norm V₀ j) (le_max_left _ _)
    have hsq_le : ‖tdIterate S T C V₀ a ω n‖ ^ 2 ≤
        ‖V₀‖ ^ 2 + ‖x n ω‖ ^ 2 := by
      have hnnV : 0 ≤ ‖V₀‖ := norm_nonneg _
      have hnnx : 0 ≤ ‖x n ω‖ := norm_nonneg _
      by_cases hle_small : ‖V₀‖ ≤ ‖x n ω‖
      · have hmax : max ‖V₀‖ ‖x n ω‖ = ‖x n ω‖ := max_eq_right hle_small
        rw [hmax] at hle
        have hle_sq : ‖tdIterate S T C V₀ a ω n‖ ^ 2 ≤ ‖x n ω‖ ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) hnnx).mpr hle
        calc ‖tdIterate S T C V₀ a ω n‖ ^ 2 ≤ ‖x n ω‖ ^ 2 := hle_sq
          _ ≤ ‖V₀‖ ^ 2 + ‖x n ω‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      · have hle' : ‖x n ω‖ ≤ ‖V₀‖ := le_of_not_ge hle_small
        have hmax : max ‖V₀‖ ‖x n ω‖ = ‖V₀‖ := max_eq_left hle'
        rw [hmax] at hle
        have hle_sq : ‖tdIterate S T C V₀ a ω n‖ ^ 2 ≤ ‖V₀‖ ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) hnnV).mpr hle
        calc ‖tdIterate S T C V₀ a ω n‖ ^ 2 ≤ ‖V₀‖ ^ 2 := hle_sq
          _ ≤ ‖V₀‖ ^ 2 + ‖x n ω‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    exact hsq_le
  have hxi_sq : ∀ (q : I) (t : ℕ),
      (streamMeasure S T C)[fun ω => (xiv q t ω) ^ 2 | ℱ t] ≤ᵐ[streamMeasure S T C]
        fun ω => (A + B * ‖V₀‖ ^ 2) + B * ‖x t ω‖ ^ 2 := by
    intro q t
    filter_upwards [hsqB t (q : S) q.2, hVbound] with ω hsqω hbd
    calc (streamMeasure S T C)[fun ω => (xiv q t ω) ^ 2 | ℱ t] ω
        ≤ A + B * ‖tdIterate S T C V₀ a ω t‖ ^ 2 := hsqω
      _ ≤ A + B * (‖V₀‖ ^ 2 + ‖x t ω‖ ^ 2) := by
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (hbd t) hB)
      _ = (A + B * ‖V₀‖ ^ 2) + B * ‖x t ω‖ ^ 2 := by ring
  have hrec : ∀ (t : ℕ) (ω : ℕ → Episode S T) (q : I),
      x (t + 1) ω q = x t ω q +
        a t * ((F (x t ω) q - x t ω q) / eta + xiv q t ω) := by
    intro t ω q
    simp only [x, xiv, F]
    have hV : tdIterate S T C V₀ a ω (t + 1) (q : S) =
        tdIterate S T C V₀ a ω t (q : S) +
          a t * pathIncrement S T (tdIterate S T C V₀ a ω t) (ω t) (q : S) := rfl
    have hsum_eq : (∑ s' : S, C.Q (q : S) s' *
        extend (fun r : I => tdIterate S T C V₀ a ω t (r : S)) s') =
        (∑ s' : S, C.Q (q : S) s' * tdIterate S T C V₀ a ω t s') := by
      apply Finset.sum_congr rfl
      intro s' _
      by_cases hs : Accessible S T C s'
      · have heq : extend (fun r : I => tdIterate S T C V₀ a ω t (r : S)) s' =
          tdIterate S T C V₀ a ω t s' := by
          simp [extend, hs]
        rw [heq]
      · have hQ0 : C.Q (q : S) s' = 0 := hQvanish q s' hs
        simp [hQ0]
    have hFid : rescaledMeanMap S T C eta
        (extend (fun r : I => tdIterate S T C V₀ a ω t (r : S))) (q : S) =
        rescaledMeanMap S T C eta (tdIterate S T C V₀ a ω t) (q : S) := by
      have hext_q : extend (fun r : I => tdIterate S T C V₀ a ω t (r : S)) (q : S) =
          tdIterate S T C V₀ a ω t (q : S) :=
        hextend_eval (fun r : I => tdIterate S T C V₀ a ω t (r : S)) q
      unfold rescaledMeanMap
      rw [hsum_eq, hext_q]
    have hmean_at : expectedIncrement S T C (tdIterate S T C V₀ a ω t) (q : S) =
        (rescaledMeanMap S T C eta (tdIterate S T C V₀ a ω t) (q : S) -
          tdIterate S T C V₀ a ω t (q : S)) / eta := by
      rw [hmean]
      unfold rescaledMeanMap
      have hne : eta ≠ 0 := ne_of_gt heta
      field_simp
      ring
    have hnoise : centeredNoise S T C (tdIterate S T C V₀ a ω t) (ω t) (q : S) =
        pathIncrement S T (tdIterate S T C V₀ a ω t) (ω t) (q : S) -
          expectedIncrement S T C (tdIterate S T C V₀ a ω t) (q : S) := rfl
    have hne : eta ≠ 0 := ne_of_gt heta
    calc tdIterate S T C V₀ a ω (t + 1) (q : S)
        = tdIterate S T C V₀ a ω t (q : S) + a t *
            (expectedIncrement S T C (tdIterate S T C V₀ a ω t) (q : S) +
              centeredNoise S T C (tdIterate S T C V₀ a ω t) (ω t) (q : S)) := by
          rw [hV, hnoise]; ring
      _ = tdIterate S T C V₀ a ω t (q : S) + a t *
          ((rescaledMeanMap S T C eta (extend (x t ω)) (q : S) -
            x t ω q) / eta + xiv q t ω) := by
          rw [hFid, hmean_at]
  have hlim := RescaledSynchronous.ae_tendsto_of_rescaled_synchronous
    (μ := streamMeasure S T C) (ℱ := ℱ) (x := x) (ξ := xiv) (a := a)
    (η := eta) (A := A + B * ‖V₀‖ ^ 2) (B := B)
    (F := F) (xstar := fun q : I => trueValue S T C (q : S))
    (v := fun q : I => w q) (β := beta)
    heta ha_pos ha_sum ha_sq
    (le_trans hA (le_add_of_nonneg_right (mul_nonneg hB (sq_nonneg _)))) hB
    hx_adapt hxi_meas hxi_mem hxi_mean hxi_sq hFmeas hw hbeta0 hbeta1
    hFcontract
    hrec
  filter_upwards [hlim] with ω hω i hi
  have hcoord : Tendsto (fun t => x t ω) atTop
      (nhds fun q : I => trueValue S T C (q : S)) := hω
  have hq := (tendsto_pi_nhds.mp hcoord) ⟨i, hi⟩
  simpa using hq
end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.AccessibleStream
