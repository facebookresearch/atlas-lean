/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import CSLibExt.MachineLearning.StochasticApproximation.Contraction
/-!
Rescaled synchronous case derived from the stochastic approximation theorem
of J. N. Tsitsiklis (1994), Theorem 3, p. 189, applied through
`Contraction.ae_tendsto_of_contraction`.
-/
@[expose] public section
namespace Cslib.MachineLearning.StochasticApproximation.RescaledSynchronous

open Filter Topology MeasureTheory
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate

/-- Synchronous rescaled contraction iteration with square-summable steps converges a.e. -/
theorem ae_tendsto_of_rescaled_synchronous
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ inferInstance}
    {x : ℕ → Ω → I → ℝ} {ξ : I → ℕ → Ω → ℝ}
    {a : ℕ → ℝ} {η A B : ℝ} {F : (I → ℝ) → (I → ℝ)}
    {xstar : I → ℝ} {v : I → ℝ} {β : ℝ}
    (hη : 0 < η)
    (ha_pos : ∀ t, 0 < a t)
    (ha_sum : Tendsto (fun n => ∑ t ∈ Finset.range n, a t) atTop atTop)
    (ha_sq : Summable fun t => a t ^ 2)
    (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx_adapt : ∀ t, StronglyMeasurable[ℱ t] (x t))
    (hξ_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (ξ i t))
    (hξ_mem : ∀ i t, MemLp (ξ i t) 2 μ)
    (hξ_mean : ∀ i t, μ[ξ i t | ℱ t] =ᵐ[μ] 0)
    (hξ_sq : ∀ i t, μ[fun ω => (ξ i t ω) ^ 2 | ℱ t] ≤ᵐ[μ]
      fun ω => A + B * ‖x t ω‖ ^ 2)
    (hF_meas : Measurable F)
    (hv : ∀ i, 0 < v i) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar))
    (hrec : ∀ t ω i, x (t + 1) ω i =
      x t ω i + a t * ((F (x t ω) i - x t ω i) / η + ξ i t ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 xstar) := by
  classical
  have hηne : η ≠ 0 := ne_of_gt hη
  have ha2_lim : Tendsto (fun t => a t ^ 2) atTop (𝓝 0) :=
    ha_sq.tendsto_atTop_zero
  have ha2_ev : ∀ᶠ t in atTop, a t ^ 2 < η ^ 2 :=
    ha2_lim.eventually (gt_mem_nhds (sq_pos_of_pos hη))
  rw [eventually_atTop] at ha2_ev
  obtain ⟨N, hN⟩ := ha2_ev
  have hle : ∀ t, a (t + N) ≤ η := by
    intro t
    have h1 := hN (t + N) (Nat.le_add_left N t)
    have ha_nn : 0 ≤ a (t + N) := (ha_pos _).le
    have hη_nn : 0 ≤ η := hη.le
    have hlt : a (t + N) < η := (sq_lt_sq₀ ha_nn hη_nn).mp h1
    exact hlt.le
  let ℱ' : Filtration ℕ inferInstance :=
    { seq := fun t => ℱ (t + N)
      mono' := fun {i j} hij => ℱ.mono (Nat.add_le_add_right hij N)
      le' := fun t => ℱ.le _ }
  let x' : ℕ → Ω → I → ℝ := fun t ω => x (t + N) ω
  let α : I → ℕ → Ω → ℝ := fun _ t _ => a (t + N) / η
  let w : I → ℕ → Ω → ℝ := fun i t ω => η * ξ i (t + N) ω
  let τ : I → I → ℕ → Ω → ℕ := fun _ _ t _ => t
  have hdelay : ∀ t ω i, delayedState x' τ i t ω = x (t + N) ω := by
    intro t ω i
    funext j
    rfl
  have hIter : IsAsyncIteration F α w τ x' := by
    intro t ω i
    have hr := hrec (t + N) ω i
    have hcomm : t + N + 1 = (t + 1) + N := by omega
    have hr' : x ((t + 1) + N) ω i =
        x (t + N) ω i + a (t + N) *
          ((F (x (t + N) ω) i - x (t + N) ω i) / η + ξ i (t + N) ω) := by
      rw [← hcomm]; exact hr
    simp only [x', α, w, τ, hdelay]
    have hid : (a (t + N) / η) *
        (F (x (t + N) ω) i - x (t + N) ω i + η * ξ i (t + N) ω) =
        a (t + N) * ((F (x (t + N) ω) i - x (t + N) ω i) / η + ξ i (t + N) ω) := by
      field_simp [hηne]
    rw [hid]
    exact hr'
  have hx0 : StronglyMeasurable[ℱ' 0] (x' 0) := by
    have h : StronglyMeasurable[ℱ (0 + N)] (x (0 + N)) := hx_adapt (0 + N)
    simpa [ℱ', x'] using h
  have hw_meas : ∀ i t, StronglyMeasurable[ℱ' (t + 1)] (w i t) := by
    intro i t
    have h := hξ_meas i (t + N)
    have heq : t + N + 1 = (t + 1) + N := by omega
    rw [heq] at h
    have h' : StronglyMeasurable[ℱ' (t + 1)] (ξ i (t + N)) := h
    simpa only [w] using h'.const_mul η
  have hα_adapt : ∀ i, StronglyAdapted ℱ' (α i) := by
    intro i t
    exact stronglyMeasurable_const
  have hτ_meas : ∀ i j t, Measurable[ℱ' t] (τ i j t) := by
    intro i j t
    exact measurable_const
  have hτ_le : ∀ i j t ω, τ i j t ω ≤ t := fun i j t ω => le_rfl
  have hτ_lim : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop := by
    exact Filter.Eventually.of_forall fun ω i j => tendsto_id
  have hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1 := by
    refine Filter.Eventually.of_forall fun ω i t => ⟨?_, ?_⟩
    · simp only [α]
      exact div_nonneg (ha_pos _).le hη.le
    · simp only [α]
      rw [div_le_one hη]
      exact hle t
  have hsum_tail_eq : ∀ n, (∑ t ∈ Finset.range n, a (t + N)) =
      (∑ t ∈ Finset.range (n + N), a t) - ∑ t ∈ Finset.range N, a t := by
    intro n
    have h := Finset.sum_range_add a N n
    have hswap : (∑ t ∈ Finset.range n, a (N + t)) =
        ∑ t ∈ Finset.range n, a (t + N) :=
      Finset.sum_congr rfl fun t _ => by rw [Nat.add_comm N t]
    have hcomm : N + n = n + N := Nat.add_comm _ _
    rw [hcomm, hswap] at h
    linarith
  have hShift' : Tendsto (fun n => ∑ t ∈ Finset.range (n + N), a t) atTop atTop :=
    ha_sum.comp ((Filter.tendsto_add_atTop_iff_nat N).mpr tendsto_id)
  have hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto
      (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop := by
    apply Filter.Eventually.of_forall
    intro ω i
    have htail : Tendsto (fun n => ∑ t ∈ Finset.range n, a (t + N)) atTop atTop := by
      simp only [hsum_tail_eq]
      exact Filter.tendsto_atTop_add_const_right atTop (-∑ t ∈ Finset.range N, a t) hShift'
    have hscale := Filter.Tendsto.atTop_mul_const (inv_pos.mpr hη) htail
    have hrewrite : (fun n => ∑ t ∈ Finset.range n, α i t ω) =
        fun n => (∑ t ∈ Finset.range n, a (t + N)) * η⁻¹ := by
      funext n
      rw [Finset.sum_mul]
      simp only [α, div_eq_mul_inv]
    rw [hrewrite]
    exact hscale
  have hsq_shift : Summable fun t => a (t + N) ^ 2 := (summable_nat_add_iff N).mpr ha_sq
  have hsq_scaled : Summable fun t => (a (t + N) / η) ^ 2 := by
    have hmul := hsq_shift.mul_left ((η ^ 2)⁻¹)
    have heq : (fun t => (η ^ 2)⁻¹ * (a (t + N) ^ 2)) =
        (fun t => (a (t + N) / η) ^ 2) := by
      funext t
      rw [div_pow, div_eq_mul_inv, mul_comm]
    rw [← heq]
    exact hmul
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, ∀ n, ∑ t ∈ Finset.range n, (a (t + N) / η) ^ 2 ≤ C0 := by
    refine ⟨∑' t, (a (t + N) / η) ^ 2, fun n => ?_⟩
    exact Summable.sum_le_tsum (Finset.range n) (fun j _ => sq_nonneg _) hsq_scaled
  have hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C0 := by
    exact Filter.Eventually.of_forall fun ω i n => by simpa [α] using hC0 n
  have hw : ∀ i t, IsCenteredNoise (ℱ' t) μ (w i t)
      fun ω => η ^ 2 * A + η ^ 2 * B * runMax (fun _ => 1) (fun s => x' s ω) t ^ 2 := by
    intro i t
    have hmem : MemLp (w i t) 2 μ := (hξ_mem i (t + N)).const_mul η
    have hmean : μ[w i t | ℱ' t] =ᵐ[μ] 0 := by
      have hsm : μ[w i t | ℱ' t] =ᵐ[μ] η • μ[ξ i (t + N) | ℱ' t] :=
        MeasureTheory.condExp_smul η (ξ i (t + N)) (ℱ' t)
      have hbase : μ[ξ i (t + N) | ℱ' t] =ᵐ[μ] 0 := hξ_mean i (t + N)
      have hzero : η • μ[ξ i (t + N) | ℱ' t] =ᵐ[μ] (0 : Ω → ℝ) := by
        have := hbase.const_smul η
        simpa using this
      exact Filter.EventuallyEq.trans hsm hzero
    have hsq : μ[fun ω => (w i t ω) ^ 2 | ℱ' t] ≤ᵐ[μ]
        fun ω => η ^ 2 * A + η ^ 2 * B * runMax (fun _ => 1) (fun s => x' s ω) t ^ 2 := by
      have hfun : (fun ω => (w i t ω) ^ 2) =
          fun ω => η ^ 2 * ((ξ i (t + N) ω) ^ 2) := by
        funext ω
        simp [w, mul_pow]
      have hsm : μ[fun ω => (w i t ω) ^ 2 | ℱ' t] =ᵐ[μ]
          η ^ 2 • μ[fun ω => (ξ i (t + N) ω) ^ 2 | ℱ' t] := by
        rw [hfun]
        exact MeasureTheory.condExp_smul (η ^ 2)
          (fun ω => (ξ i (t + N) ω) ^ 2) (ℱ' t)
      have hgiven : μ[fun ω => (ξ i (t + N) ω) ^ 2 | ℱ' t] ≤ᵐ[μ]
          fun ω => A + B * ‖x (t + N) ω‖ ^ 2 := hξ_sq i (t + N)
      have hnorm : ∀ᵐ ω ∂μ, ‖x' t ω‖ ≤
          runMax (fun _ => 1) (fun s => x' s ω) t := by
        refine Filter.Eventually.of_forall fun ω => ?_
        have h1 : weightedMaxNorm (fun _ => 1) (x' t ω) = ‖x' t ω‖ :=
          weightedMaxNorm_one_eq_norm _
        have h2 : weightedMaxNorm (fun _ => 1) (x' t ω) ≤
            runMax (fun _ => 1) (fun s => x' s ω) t :=
          weightedMaxNorm_le_runMax (fun _ : I => (1 : ℝ)) (fun n : ℕ => x' n ω)
            (s := t) (t := t) (le_refl t)
        rw [h1] at h2
        simpa [x'] using h2
      filter_upwards [hsm, hgiven, hnorm] with ω hsmω hgivω hleω
      have hnonneg : 0 ≤ runMax (fun _ => 1) (fun s => x' s ω) t :=
        (norm_nonneg _).trans hleω
      have hrun_nonneg : 0 ≤ (runMax (fun _ => 1) (fun s => x' s ω) t) ^ 2 :=
        sq_nonneg _
      have hsq_le : ‖x (t + N) ω‖ ^ 2 ≤
          (runMax (fun _ => 1) (fun s => x' s ω) t) ^ 2 := by
        have hx_eq : x (t + N) ω = x' t ω := rfl
        rw [hx_eq]
        exact (sq_le_sq₀ (norm_nonneg _) hnonneg).mpr hleω
      have hη2 : (0 : ℝ) ≤ η ^ 2 := sq_nonneg η
      have hBmul : B * ‖x (t + N) ω‖ ^ 2 ≤
          B * (runMax (fun _ => 1) (fun s => x' s ω) t) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le hB
      have hbase_le : A + B * ‖x (t + N) ω‖ ^ 2 ≤
          A + B * (runMax (fun _ => 1) (fun s => x' s ω) t) ^ 2 := by
        exact add_le_add le_rfl hBmul
      have hmul2 : η ^ 2 * (A + B * ‖x (t + N) ω‖ ^ 2) ≤
          η ^ 2 * (A + B * (runMax (fun _ => 1) (fun s => x' s ω) t) ^ 2) :=
        mul_le_mul_of_nonneg_left hbase_le hη2
      have hle_eq : (η ^ 2 • μ[fun ω => (ξ i (t + N) ω) ^ 2 | ℱ' t]) ω =
          η ^ 2 * (μ[fun ω => (ξ i (t + N) ω) ^ 2 | ℱ' t] ω) := by rfl
      have hdist : η ^ 2 * (A + B * (runMax (fun _ => 1) (fun s => x' s ω) t) ^ 2) =
          η ^ 2 * A + η ^ 2 * B * (runMax (fun _ => 1) (fun s => x' s ω) t) ^ 2 := by
        ring
      rw [hle_eq] at hsmω
      rw [hsmω]
      calc η ^ 2 * (μ[fun ω => (ξ i (t + N) ω) ^ 2 | ℱ' t] ω)
          ≤ η ^ 2 * (A + B * ‖x (t + N) ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hgivω hη2
        _ ≤ η ^ 2 * (A + B * (runMax (fun _ => 1) (fun s => x' s ω) t) ^ 2) := hmul2
        _ = η ^ 2 * A + η ^ 2 * B * (runMax (fun _ => 1) (fun s => x' s ω) t) ^ 2 := hdist
    exact IsCenteredNoise.of_memLp hmem hmean hsq
  have main := Cslib.MachineLearning.StochasticApproximation.Contraction.ae_tendsto_of_contraction
    (μ := μ) (ℱ := ℱ') (F := F) (xstar := xstar) (v := v)
    (A := η ^ 2 * A) (B := η ^ 2 * B) (C := C0)
    hIter hτ_le hτ_lim hx0 hw_meas hα_adapt hτ_meas hF_meas hw hα01 hα_div hα_sq
    hv hβ hβ1 hF
  filter_upwards [main] with ω hω
  have hshift : Tendsto (fun t => x' t ω) atTop (𝓝 xstar) := hω
  simpa [x'] using (Filter.tendsto_add_atTop_iff_nat N).mp hshift

end Cslib.MachineLearning.StochasticApproximation.RescaledSynchronous
