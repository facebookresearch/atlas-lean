/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BiomarkerSheddingSDE
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.ItoDensity

/-!
# Mean and variance of the square-root-noise biomarker SDE

For a Brownian motion `W` adapted to a filtration `F`, with increments independent of the past,
a continuous shedding rate `f` with `f t ≥ 0` for `t ≥ 0` and `c₀ > 0`, every solution `C` of
`dC = (f(t) - η C) dt + σ √C dW`, `C 0 = c₀` (`IsSolutionFrom` with `g y = σ √y`, started at
time `0`) is square integrable at every time `t`, with mean `meanCurve η c₀ f t` and variance
`sqrtVariance σ η c₀ f t`.

## Proof outline

Write `I` for the Itô integral of `H = σ √C` and `m = meanCurve η c₀ f`.

1. **Conditional isometry.** For `a ≤ b` and `A ∈ F a`,
   `E[1_A (I_b - I_a)²] = E[1_A ∫_a^b H²]`: restricting an elementary approximation of `H` to
   `(a, b] × A` gives an elementary approximation of `1_{(a, b] × A} H`.
2. **Positivity.** Since `√y = 0` for `y ≤ 0`, the integrand vanishes where `C ≤ 0`. The process
   `J = C - c₀ - ∫_0^· (f - η C)` is a continuous version of `I`. By the conditional isometry
   applied to the martingale transform `∑_k 1_{C < 0 at t₀, …, t_k} (I_{t_{k+1}} - I_{t_k})` on
   finer and finer grids, `J` is almost surely constant on every rational interval on which
   `C < 0`. There `C` solves `C' = f - η C ≥ -η C`, so `e^{η t} C t` cannot decrease from the
   last zero, and `C ≥ 0` almost surely.
3. **Variation of constants.** Pathwise, `C t = m t + J t - η e^{-η t} L t` with
   `L t = ∫_0^t e^{η r} J r dr`.
4. **Moments.** The martingale property gives `E[J t] = 0` and `E[J t J s] = E[J s²]` for
   `s ≤ t`. By the Itô isometry and positivity, `E[J s²] = σ² ∫_0^s m`. Fubini then computes
   `E[J t L t]` and `E[L t²]`, and the variance curve is identified through the uniqueness part
   of `sqrtSecondMoment_ode`.

## Main results

* `squareRoot_moments`: square integrability, mean and variance of every solution.

## References

* P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer
  biomarker release", Bulletin of Mathematical Biology (2026),
  <https://doi.org/10.1007/s11538-026-01665-9>, Theorem 5, Eq. (8), and Appendix B.1.5,
  Eq. (B30).
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer,
  1991, Section 3.2.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.BiomarkerSheddingSDEWanted

section ItoFacts

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- The Itô integral vanishes almost surely at time `0`. -/
private theorem itoIntegral_zero_ae (hW : IsPreBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsItoApproximable P F H 0) :
    itoIntegral P F W H 0 =ᵐ[P] 0 := by
  have h := lintegral_itoIntegral_sq hW hWF hInd hH
  simp only [NNReal.coe_zero, Set.Ioc_self, Measure.restrict_empty, lintegral_zero_measure,
    lintegral_zero] at h
  have hm : AEMeasurable (fun ω ↦ ‖itoIntegral P F W H 0 ω‖ₑ ^ 2) P :=
    (memLp_itoIntegral P F W H 0).aestronglyMeasurable.eNorm.pow_const 2
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h] with ω hω
  simpa using hω

/-- Orthogonality of martingale increments to square-integrable past factors. -/
private theorem integral_mul_itoIntegral (hW : IsPreBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {H : ℝ≥0 → Ω → ℝ} (hH : ∀ t, IsItoApproximable P F H t) {s t : ℝ≥0} (hst : s ≤ t)
    {Z : Ω → ℝ} (hZm : StronglyMeasurable[F s] Z) (hZ : MemLp Z 2 P) :
    ∫ ω, Z ω * itoIntegral P F W H t ω ∂P = ∫ ω, Z ω * itoIntegral P F W H s ω ∂P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hM := martingale_itoIntegral hW hWF hInd hH
  have hIt := memLp_itoIntegral P F W H t
  have hZI : Integrable (Z * itoIntegral P F W H t) P := hZ.integrable_mul hIt
  calc ∫ ω, Z ω * itoIntegral P F W H t ω ∂P
      = ∫ ω, (P[Z * itoIntegral P F W H t | F s]) ω ∂P := (integral_condExp (F.le s)).symm
    _ = ∫ ω, Z ω * itoIntegral P F W H s ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hZm hZI (hIt.integrable one_le_two),
        hM.condExp_ae_eq hst] with ω h1 h2
      rw [h1, Pi.mul_apply, h2]

/-- The process `X` masked to times in `(a, b]` and outcomes in `A`. -/
private noncomputable def mask (a b : ℝ≥0) (A : Set Ω) (X : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    ℝ :=
  ((Set.Ioc a b) ×ˢ A).indicator (Function.uncurry X) (u, ω)

open Classical in
private theorem mask_apply (a b : ℝ≥0) (A : Set Ω) (X : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    mask a b A X u ω = if u ∈ Set.Ioc a b ∧ ω ∈ A then X u ω else 0 := by
  simp only [mask, Set.indicator_apply, Set.mem_prod, Function.uncurry_apply_pair]

/-- An elementary integrand restricted to times in `(a, b]` and outcomes in `A ∈ F a`. -/
private noncomputable def clampInt (K : ElementaryIntegrand F) {a b : ℝ≥0} (hab : a ≤ b)
    {A : Set Ω} (hA : MeasurableSet[F a] A) : ElementaryIntegrand F where
  n := K.n
  time i := min (max (K.time i) a) b
  monotone_time i j hij := min_le_min (max_le_max (K.monotone_time hij) le_rfl) le_rfl
  coeff i := if K.time i.castSucc ≤ b then A.indicator (K.coeff i) else 0
  measurable_coeff i := by
    split_ifs with h
    · have h1 : K.time i.castSucc ≤ min (max (K.time i.castSucc) a) b :=
        le_min (le_max_left _ _) h
      have h2 : a ≤ min (max (K.time i.castSucc) a) b := le_min (le_max_right _ _) hab
      exact ((K.measurable_coeff i).mono (F.mono h1) le_rfl).indicator (F.mono h2 _ hA)
    · exact measurable_const
  bound := max K.bound 0
  abs_coeff_le i ω := by
    classical
    split_ifs
    · rw [Set.indicator_apply]
      split_ifs
      · exact (K.abs_coeff_le i ω).trans (le_max_left _ _)
      · simp
    · simp

private theorem mem_Ioc_clamp {a b τ τ' u : ℝ≥0} :
    u ∈ Set.Ioc (min (max τ a) b) (min (max τ' a) b) ↔
      u ∈ Set.Ioc τ τ' ∧ u ∈ Set.Ioc a b := by
  simp only [Set.mem_Ioc, min_lt_iff, max_lt_iff, le_min_iff, le_max_iff]
  constructor
  · rintro ⟨h1 | h1, h2 | h2, h3⟩
    · exact ⟨⟨h1.1, h2⟩, h1.2, h3⟩
    · exact absurd h2 (not_le.2 h1.2)
    · exact absurd h3 (not_le.2 h1)
    · exact absurd h3 (not_le.2 h1)
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨Or.inl ⟨h1, h3⟩, Or.inl h2, h4⟩

private theorem toProcess_clampInt (K : ElementaryIntegrand F) {a b : ℝ≥0} (hab : a ≤ b)
    {A : Set Ω} (hA : MeasurableSet[F a] A) (u : ℝ≥0) (ω : Ω) :
    (clampInt K hab hA).toProcess u ω = mask a b A K.toProcess u ω := by
  classical
  rw [mask_apply]
  simp only [ElementaryIntegrand.toProcess, clampInt]
  split_ifs with h
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : u ∈ Set.Ioc (K.time i.castSucc) (K.time i.succ)
    · have h2 : K.time i.castSucc ≤ b := h1.1.le.trans h.1.2
      simp [Set.indicator_of_mem (mem_Ioc_clamp.2 ⟨h1, h.1⟩), Set.indicator_of_mem h1,
        h2, Set.indicator_of_mem h.2]
    · rw [Set.indicator_of_notMem (fun h' ↦ h1 (mem_Ioc_clamp.1 h').1),
        Set.indicator_of_notMem h1]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : u ∈ Set.Ioc (min (max (K.time i.castSucc) a) b)
        (min (max (K.time i.succ) a) b)
    · have hu := (mem_Ioc_clamp.1 h1).2
      have hω : ω ∉ A := fun hω ↦ h ⟨hu, hω⟩
      rw [Set.indicator_of_mem h1]
      split_ifs <;> simp [hω]
    · exact Set.indicator_of_notMem h1 _

private theorem W_clamp (W : ℝ≥0 → Ω → ℝ) {a b : ℝ≥0} (hab : a ≤ b) (τ : ℝ≥0) (ω : Ω) :
    W (min (max τ a) b) ω = W (min τ b) ω - W (min τ a) ω + W a ω := by
  rcases le_total τ a with h | h
  · rw [max_eq_right h, min_eq_left hab, min_eq_left (h.trans hab), min_eq_left h]
    ring
  · rw [max_eq_left h, min_eq_right h]
    rcases le_total τ b with h' | h'
    · rw [min_eq_left h']
      ring
    · rw [min_eq_right h']
      ring

private theorem itoIntegral_clampInt (K : ElementaryIntegrand F) {a b : ℝ≥0} (hab : a ≤ b)
    {A : Set Ω} (hA : MeasurableSet[F a] A) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (clampInt K hab hA).itoIntegral W b ω =
      A.indicator (fun ω ↦ K.itoIntegral W b ω - K.itoIntegral W a ω) ω := by
  simp only [ElementaryIntegrand.itoIntegral, clampInt]
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [min_eq_left (min_le_right _ _), min_eq_left (min_le_right _ _)]
    split_ifs with h
    · rw [Set.indicator_of_mem hω, W_clamp W hab, W_clamp W hab]
      ring
    · have h' : b ≤ K.time i.castSucc := le_of_lt (not_le.1 h)
      have h'' : b ≤ K.time i.succ := h'.trans (K.monotone_time (Fin.castSucc_le_succ i))
      rw [min_eq_right h', min_eq_right h'', min_eq_right (hab.trans h'),
        min_eq_right (hab.trans h'')]
      simp
  · rw [Set.indicator_of_notMem hω]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs <;> simp [hω]

private theorem toNNReal_mem_Ioc_iff {a b : ℝ≥0} {u : ℝ} :
    u.toNNReal ∈ Set.Ioc a b ↔ u ∈ Set.Ioc (a : ℝ) b := by
  simp only [Set.mem_Ioc, Real.lt_toNNReal_iff_coe_lt, Real.toNNReal_le_iff_le_coe]

/-- `L²` convergence of representatives, in `eLpNorm` form. -/
private theorem tendsto_eLpNorm_sub_of_tendsto_toL2 {X : ℕ → Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 P)
    {Y : Lp ℝ 2 P} {g : Ω → ℝ} (hg : g =ᵐ[P] Y)
    (h : Tendsto (fun n ↦ toL2 P (X n)) atTop (𝓝 Y)) :
    Tendsto (fun n ↦ eLpNorm (X n - g) 2 P) atTop (𝓝 0) := by
  rw [tendsto_iff_edist_tendsto_0] at h
  refine h.congr fun n ↦ ?_
  rw [Lp.edist_def]
  refine eLpNorm_congr_ae ?_
  have h1 : (toL2 P (X n) : Ω → ℝ) =ᵐ[P] X n := by
    simp only [toL2, hX n, ↓reduceDIte]
    exact (hX n).coeFn_toLp
  filter_upwards [h1, hg] with ω h1 h2
  simp [h1, h2]

/-- **Conditional Itô isometry.** For `a ≤ b` and `A ∈ F a`,
`E[1_A (I_b - I_a)²] = E[1_A ∫_a^b H²]`. -/
private theorem lintegral_indicator_itoIntegral_sub_sq (hW : IsPreBrownianReal W P)
    (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {H : ℝ≥0 → Ω → ℝ} (hH : ∀ t, IsItoApproximable P F H t) {a b : ℝ≥0} (hab : a ≤ b)
    {A : Set Ω} (hA : MeasurableSet[F a] A) :
    ∫⁻ ω, A.indicator (fun ω ↦ ‖itoIntegral P F W H b ω - itoIntegral P F W H a ω‖ₑ ^ 2) ω ∂P =
      ∫⁻ ω, A.indicator (fun ω ↦ ∫⁻ u in Set.Ioc (a : ℝ) b, ‖H u.toNNReal ω‖ₑ ^ 2) ω ∂P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hAm : MeasurableSet A := F.le a _ hA
  obtain ⟨hHm, Hn, hconv⟩ := hH b
  set K := mask a b A H with hKdef
  set Kn : ℕ → ElementaryIntegrand F := fun n ↦ clampInt (Hn n) hab hA
  have hKdist : ∀ n, integrandDist P (Kn n).toProcess K b ≤
      integrandDist P (Hn n).toProcess H b := by
    intro n
    refine lintegral_mono fun ω ↦ lintegral_mono fun u ↦ ?_
    simp only [Kn, toProcess_clampInt, hKdef, mask_apply]
    split_ifs
    · exact le_rfl
    · simp
  have hKconv : Tendsto (fun n ↦ integrandDist P (Kn n).toProcess K b) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ ↦ bot_le) hKdist
  have hKm : Measurable fun p : ℝ × Ω ↦ restrictIoc K b p.1.toNNReal p.2 := by
    have hS : MeasurableSet {p : ℝ × Ω | p.1.toNNReal ∈ Set.Ioc a b ∧ p.2 ∈ A} :=
      ((measurable_real_toNNReal.comp measurable_fst) measurableSet_Ioc).inter
        (measurable_snd hAm)
    have hEq : (fun p : ℝ × Ω ↦ restrictIoc K b p.1.toNNReal p.2) =
        {p : ℝ × Ω | p.1.toNNReal ∈ Set.Ioc a b ∧ p.2 ∈ A}.indicator
          (fun p ↦ restrictIoc H b p.1.toNNReal p.2) := by
      classical
      funext p
      simp only [restrictIoc, hKdef, mask_apply, Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases h1 : p.1.toNNReal ∈ Set.Ioc a b ∧ p.2 ∈ A
      · have h2 : p.1.toNNReal ∈ Set.Ioc 0 b := ⟨lt_of_le_of_lt zero_le h1.1.1, h1.1.2⟩
        simp [h1, h2]
      · simp only [h1, ite_false]
        split_ifs <;> rfl
    rw [hEq]
    exact hHm.indicator hS
  have happK : IsItoApproximable P F K b := ⟨hKm, Kn, hKconv⟩
  have iso := lintegral_itoIntegral_sq hW hWF hInd happK
  -- identification of the Itô integral of `K`
  have hHma : Measurable fun p : ℝ × Ω ↦ restrictIoc H a p.1.toNNReal p.2 := by
    rw [← restrictIoc_restrictIoc_of_le H hab]
    exact measurable_restrictIoc hHm a
  have hconva : Tendsto (fun n ↦ integrandDist P (Hn n).toProcess H a) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ ↦ bot_le)
      fun _ ↦ lintegral_mono fun _ ↦
        lintegral_mono_set (Set.Ioc_subset_Ioc_right (by exact_mod_cast hab))
  have e1 := tendsto_eLpNorm_sub_of_tendsto_toL2 (fun n ↦ (Kn n).memLp_itoIntegral hW b)
    (itoIntegral_ae_eq P F W K b) (tendsto_toL2_itoIntegral hW hWF hInd hKm hKconv)
  have e2 := tendsto_eLpNorm_sub_of_tendsto_toL2 (fun n ↦ (Hn n).memLp_itoIntegral hW b)
    (itoIntegral_ae_eq P F W H b) (tendsto_toL2_itoIntegral hW hWF hInd hHm hconv)
  have e3 := tendsto_eLpNorm_sub_of_tendsto_toL2 (fun n ↦ (Hn n).memLp_itoIntegral hW a)
    (itoIntegral_ae_eq P F W H a) (tendsto_toL2_itoIntegral hW hWF hInd hHma hconva)
  set IK := itoIntegral P F W K b
  set D : Ω → ℝ := A.indicator (fun ω ↦ itoIntegral P F W H b ω - itoIntegral P F W H a ω)
  have hbound : ∀ n, eLpNorm (IK - D) 2 P ≤
      eLpNorm ((Kn n).itoIntegral W b - IK) 2 P +
        (eLpNorm ((Hn n).itoIntegral W b - itoIntegral P F W H b) 2 P +
          eLpNorm ((Hn n).itoIntegral W a - itoIntegral P F W H a) 2 P) := by
    intro n
    have hsplit : IK - D = -((Kn n).itoIntegral W b - IK) + ((Kn n).itoIntegral W b - D) := by
      abel
    rw [hsplit]
    refine (eLpNorm_add_le one_le_two).trans ?_
    rw [eLpNorm_neg]
    gcongr
    have hfun : (Kn n).itoIntegral W b - D = A.indicator
        (((Hn n).itoIntegral W b - itoIntegral P F W H b) -
          ((Hn n).itoIntegral W a - itoIntegral P F W H a)) := by
      funext ω
      simp only [Pi.sub_apply, Kn, itoIntegral_clampInt, D]
      by_cases hωA : ω ∈ A
      · simp only [Set.indicator_of_mem hωA, Pi.sub_apply]
        ring
      · simp only [Set.indicator_of_notMem hωA]
        ring
    rw [hfun]
    exact (eLpNorm_indicator_le _ hAm.nullMeasurableSet).trans
      (eLpNorm_sub_le one_le_two)
  have hlim : Tendsto (fun n ↦ eLpNorm ((Kn n).itoIntegral W b - IK) 2 P +
      (eLpNorm ((Hn n).itoIntegral W b - itoIntegral P F W H b) 2 P +
        eLpNorm ((Hn n).itoIntegral W a - itoIntegral P F W H a) 2 P)) atTop (𝓝 0) := by
    simpa using e1.add (e2.add e3)
  have hzero : eLpNorm (IK - D) 2 P = 0 :=
    le_antisymm (ge_of_tendsto' hlim hbound) bot_le
  have hIKD : IK =ᵐ[P] D := by
    have := (eLpNorm_eq_zero_iff two_ne_zero).1 hzero
    filter_upwards [this] with ω hω
    simpa [sub_eq_zero] using hω
  -- conclusion
  calc ∫⁻ ω, A.indicator (fun ω ↦ ‖itoIntegral P F W H b ω - itoIntegral P F W H a ω‖ₑ ^ 2) ω ∂P
      = ∫⁻ ω, ‖IK ω‖ₑ ^ 2 ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hIKD] with ω hω
        rw [hω]
        by_cases hωA : ω ∈ A <;> simp [D, hωA]
    _ = ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) b, ‖K u.toNNReal ω‖ₑ ^ 2) ∂P := iso
    _ = ∫⁻ ω, A.indicator (fun ω ↦ ∫⁻ u in Set.Ioc (a : ℝ) b, ‖H u.toNNReal ω‖ₑ ^ 2) ω ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]
          have : ∀ u : ℝ, ‖K u.toNNReal ω‖ₑ ^ 2 =
              (Set.Ioc (a : ℝ) b).indicator (fun u ↦ ‖H u.toNNReal ω‖ₑ ^ 2) u := by
            intro u
            simp only [hKdef, mask_apply, hω, and_true, Set.indicator_apply,
              toNNReal_mem_Ioc_iff]
            split_ifs <;> simp
          simp_rw [this]
          rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            Set.inter_eq_left.2 (Set.Ioc_subset_Ioc_left a.coe_nonneg)]
        · rw [Set.indicator_of_notMem hω]
          simp [hKdef, mask_apply, hω]

end ItoFacts

section Locality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private theorem lintegral_enorm_sq_eq {g : Ω → ℝ} (hg : MemLp g 2 P) :
    ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, g ω ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Isometry for a martingale transform of the Itô integral with indicator weights. -/
private theorem lintegral_sum_indicator_sq (hW : IsPreBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {H : ℝ≥0 → Ω → ℝ} (hH : ∀ t, IsItoApproximable P F H t) {t : ℕ → ℝ≥0} (ht : Monotone t)
    {G : ℕ → Set Ω} (hG : ∀ k, MeasurableSet[F (t k)] (G k)) (n : ℕ) :
    ∫⁻ ω, ‖∑ k ∈ Finset.range n, (G k).indicator
        (fun ω ↦ itoIntegral P F W H (t (k + 1)) ω - itoIntegral P F W H (t k) ω) ω‖ₑ ^ 2 ∂P =
      ∑ k ∈ Finset.range n, ∫⁻ ω, (G k).indicator
        (fun ω ↦ ∫⁻ u in Set.Ioc (t k : ℝ) (t (k + 1)), ‖H u.toNNReal ω‖ₑ ^ 2) ω ∂P := by
  classical
  have := hW.isGaussianProcess.isProbabilityMeasure
  set I := itoIntegral P F W H with hIdef
  set a : ℕ → Ω → ℝ := fun k ↦ (G k).indicator (fun ω ↦ I (t (k + 1)) ω - I (t k) ω)
    with hadef
  have hGm : ∀ k, MeasurableSet (G k) := fun k ↦ F.le _ _ (hG k)
  have hIL : ∀ s, MemLp (I s) 2 P := fun s ↦ memLp_itoIntegral P F W H s
  have haL : ∀ k, MemLp (a k) 2 P := fun k ↦
    ((hIL _).sub (hIL _)).indicator (hGm k).nullMeasurableSet
  have hadapt : ∀ s, StronglyMeasurable[F s] (I s) :=
    (martingale_itoIntegral hW hWF hInd hH).stronglyAdapted
  have hcross : ∀ k l, k < l → ∫ ω, a k ω * a l ω ∂P = 0 := by
    intro k l hkl
    set Z : Ω → ℝ := (G l).indicator (a k) with hZdef
    have hZm : StronglyMeasurable[F (t l)] Z := by
      have h1 : StronglyMeasurable[F (t l)] (fun ω ↦ I (t (k + 1)) ω - I (t k) ω) :=
        ((hadapt _).mono (F.mono (ht (Nat.succ_le_of_lt hkl)))).sub
          ((hadapt _).mono (F.mono (ht hkl.le)))
      exact (h1.indicator (F.mono (ht hkl.le) _ (hG k))).indicator (hG l)
    have hZ : MemLp Z 2 P := (haL k).indicator (hGm l).nullMeasurableSet
    have heq : (fun ω ↦ a k ω * a l ω) =
        fun ω ↦ Z ω * I (t (l + 1)) ω - Z ω * I (t l) ω := by
      funext ω
      simp only [hadef, hZdef, Set.indicator_apply]
      split_ifs <;> ring
    have hi1 : Integrable (fun ω ↦ Z ω * I (t (l + 1)) ω) P := hZ.integrable_mul (hIL _)
    have hi2 : Integrable (fun ω ↦ Z ω * I (t l) ω) P := hZ.integrable_mul (hIL _)
    rw [heq, integral_sub hi1 hi2,
      integral_mul_itoIntegral hW hWF hInd hH (ht (Nat.le_succ l)) hZm hZ, sub_self]
  have hint2 : ∀ k l, Integrable (fun ω ↦ a k ω * a l ω) P := fun k l ↦
    (haL k).integrable_mul (haL l)
  have hsq : ∫ ω, (∑ k ∈ Finset.range n, a k ω) ^ 2 ∂P =
      ∑ k ∈ Finset.range n, ∫ ω, a k ω ^ 2 ∂P := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint2 k l]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hint2 k l, Finset.sum_eq_single k]
    · intro l _ hlk
      rcases lt_or_gt_of_ne hlk with h | h
      · rw [show (fun ω ↦ a k ω * a l ω) = fun ω ↦ a l ω * a k ω from
          funext fun _ ↦ mul_comm _ _]
        exact hcross l k h
      · exact hcross k l h
    · intro h
      exact absurd hk h
  have hSL : MemLp (fun ω ↦ ∑ k ∈ Finset.range n, a k ω) 2 P :=
    memLp_finsetSum _ fun k _ ↦ haL k
  calc ∫⁻ ω, ‖∑ k ∈ Finset.range n, a k ω‖ₑ ^ 2 ∂P
      = ENNReal.ofReal (∑ k ∈ Finset.range n, ∫ ω, a k ω ^ 2 ∂P) := by
        rw [lintegral_enorm_sq_eq hSL, hsq]
    _ = ∑ k ∈ Finset.range n, ∫⁻ ω, ‖a k ω‖ₑ ^ 2 ∂P := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
        exact Finset.sum_congr rfl fun k _ ↦ (lintegral_enorm_sq_eq (haL k)).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← lintegral_indicator_itoIntegral_sub_sq hW hWF hInd hH (ht (Nat.le_succ k)) (hG k)]
        refine lintegral_congr fun ω ↦ ?_
        simp only [hadef, Set.indicator_apply]
        split_ifs <;> simp [hIdef]

/-- The uniform grid `a = t₀ ≤ t₁ ≤ ⋯ ≤ t_{n+1} = b`. -/
private noncomputable def grid (a b : ℝ≥0) (n k : ℕ) : ℝ≥0 := a + k * ((b - a) / (n + 1))

private theorem grid_mono (a b : ℝ≥0) (n : ℕ) : Monotone (grid a b n) := fun i j hij ↦ by
  unfold grid
  gcongr

private theorem grid_zero (a b : ℝ≥0) (n : ℕ) : grid a b n 0 = a := by
  simp [grid]

private theorem grid_last {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) : grid a b n (n + 1) = b := by
  have h : (n : ℝ≥0) + 1 ≠ 0 := by positivity
  unfold grid
  rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ (b - a) h, add_tsub_cancel_of_le hab]

private theorem le_grid (a b : ℝ≥0) (n k : ℕ) : a ≤ grid a b n k := le_self_add

private theorem grid_le {a b : ℝ≥0} (hab : a ≤ b) {n k : ℕ} (hk : k ≤ n + 1) :
    grid a b n k ≤ b :=
  (grid_mono a b n hk).trans (grid_last hab n).le

private theorem grid_succ_sub {a b : ℝ≥0} (hab : a ≤ b) (n k : ℕ) :
    (grid a b n (k + 1) : ℝ) - grid a b n k = ((b : ℝ) - a) / (n + 1) := by
  simp only [grid, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div,
    NNReal.coe_sub hab, Nat.cast_add, Nat.cast_one]
  push_cast
  ring

/-- The outcomes whose path is negative at the grid points `t₀, …, t_k`. -/
private def gridSet (X : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) (n k : ℕ) : Set Ω :=
  {ω | ∀ j ≤ k, X (grid a b n j) ω < 0}

private theorem measurableSet_gridSet {X : ℝ≥0 → Ω → ℝ} (hX : Adapted F X) (a b : ℝ≥0)
    (n k : ℕ) : MeasurableSet[F (grid a b n k)] (gridSet X a b n k) := by
  have : gridSet X a b n k = ⋂ j, ⋂ (_ : j ≤ k), {ω | X (grid a b n j) ω < 0} := by
    ext ω
    simp [gridSet]
  rw [this]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦ ?_
  exact ((hX _).mono (F.mono (grid_mono a b n hj)) le_rfl) measurableSet_Iio

private theorem disjoint_grid (a b : ℝ≥0) (n : ℕ) {k l : ℕ} (hkl : k ≠ l) :
    Disjoint (Set.Ioc (grid a b n k : ℝ) (grid a b n (k + 1)))
      (Set.Ioc (grid a b n l : ℝ) (grid a b n (l + 1))) := by
  rcases lt_or_gt_of_ne hkl with h | h
  · exact Set.Ioc_disjoint_Ioc_of_le (by exact_mod_cast grid_mono a b n (Nat.succ_le_of_lt h))
  · exact (Set.Ioc_disjoint_Ioc_of_le
      (by exact_mod_cast grid_mono a b n (Nat.succ_le_of_lt h))).symm

/-- The weighted grid sums tend to `0`. -/
private theorem tendsto_grid_sum [IsFiniteMeasure P] {H X : ℝ≥0 → Ω → ℝ}
    (hHm : Measurable fun p : ℝ × Ω ↦ H p.1.toNNReal p.2) (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (X · ω)) (hHX : ∀ u ω, X u ω ≤ 0 → H u ω = 0) {a b : ℝ≥0}
    (hab : a ≤ b)
    (hfin : ∫⁻ ω, (∫⁻ u in Set.Ioc (a : ℝ) b, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), ∫⁻ ω, (gridSet X a b n k).indicator
        (fun ω ↦ ∫⁻ u in Set.Ioc (grid a b n k : ℝ) (grid a b n (k + 1)),
          ‖H u.toNNReal ω‖ₑ ^ 2) ω ∂P) atTop (𝓝 0) := by
  classical
  set g : ℝ → Ω → ℝ≥0∞ := fun u ω ↦ ‖H u.toNNReal ω‖ₑ ^ 2 with hgdef
  have hgm : Measurable fun p : Ω × ℝ ↦ g p.2 p.1 :=
    ((hHm.comp measurable_swap).eNorm).pow_const 2
  have hgu : ∀ ω, Measurable fun u ↦ g u ω := fun ω ↦
    hgm.comp (measurable_const.prodMk measurable_id)
  have hGm : ∀ n k, MeasurableSet (gridSet X a b n k) := by
    intro n k
    have : gridSet X a b n k = ⋂ j, ⋂ (_ : j ≤ k), {ω | X (grid a b n j) ω < 0} := by
      ext ω
      simp [gridSet]
    rw [this]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hXm _) measurableSet_Iio
  have hint : ∀ c d : ℝ, Measurable fun ω ↦ ∫⁻ u in Set.Ioc c d, g u ω := fun c d ↦
    hgm.lintegral_prod_right'
  set Fn : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ∑ k ∈ Finset.range (n + 1), (gridSet X a b n k).indicator
    (fun ω ↦ ∫⁻ u in Set.Ioc (grid a b n k : ℝ) (grid a b n (k + 1)), g u ω) ω with hFn
  set ψ : ℕ → ℝ → Ω → ℝ≥0∞ := fun n u ω ↦ ∑ k ∈ Finset.range (n + 1),
    (gridSet X a b n k).indicator
      (fun ω ↦ (Set.Ioc (grid a b n k : ℝ) (grid a b n (k + 1))).indicator (g · ω) u) ω
    with hψ
  have hsub : ∀ n k, k ∈ Finset.range (n + 1) →
      Set.Ioc (grid a b n k : ℝ) (grid a b n (k + 1)) ⊆ Set.Ioc (a : ℝ) b := by
    intro n k hk
    refine Set.Ioc_subset_Ioc (by exact_mod_cast le_grid a b n k) ?_
    exact_mod_cast grid_le hab (Nat.succ_le_of_lt (Finset.mem_range.1 hk))
  have hrep : ∀ n ω, Fn n ω = ∫⁻ u in Set.Ioc (a : ℝ) b, ψ n u ω := by
    intro n ω
    simp only [hFn, hψ]
    rw [lintegral_finsetSum _ fun k _ ↦ ?_]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      by_cases hω : ω ∈ gridSet X a b n k
      · simp only [Set.indicator_of_mem hω]
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.2 (hsub n k hk)]
      · simp [Set.indicator_of_notMem hω]
    · by_cases hω : ω ∈ gridSet X a b n k
      · simp only [Set.indicator_of_mem hω]
        exact (hgu ω).indicator measurableSet_Ioc
      · simp only [Set.indicator_of_notMem hω]
        exact measurable_const
  have hψle : ∀ n u ω, ψ n u ω ≤ g u ω := by
    intro n u ω
    simp only [hψ]
    by_cases hk : ∃ k ∈ Finset.range (n + 1), u ∈ Set.Ioc (grid a b n k : ℝ) (grid a b n (k + 1))
    · obtain ⟨k₀, hk₀, hu⟩ := hk
      rw [Finset.sum_eq_single k₀]
      · refine (Set.indicator_le_self _ _ _).trans ?_
        exact Set.indicator_le_self _ _ _
      · intro k _ hkk
        have hu' : u ∉ Set.Ioc (grid a b n k : ℝ) (grid a b n (k + 1)) := fun h ↦
          Set.disjoint_left.1 (disjoint_grid a b n hkk) h hu
        simp [Set.indicator_of_notMem hu']
      · intro h
        exact absurd hk₀ h
    · push Not at hk
      rw [Finset.sum_eq_zero fun k hk' ↦ by simp [Set.indicator_of_notMem (hk k hk')]]
      exact zero_le
  have hFm : ∀ n, Measurable (Fn n) := fun n ↦
    Finset.measurable_sum _ fun k _ ↦ (hint _ _).indicator (hGm n k)
  have hB : ∀ n ω, Fn n ω ≤ ∫⁻ u in Set.Ioc (a : ℝ) b, g u ω := fun n ω ↦ by
    rw [hrep]
    exact lintegral_mono fun u ↦ hψle n u ω
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Fn n ω) atTop (𝓝 0) := by
    filter_upwards [hXc, ae_lt_top (hint a b) hfin] with ω hc hfinω
    simp_rw [hrep]
    have h0 : (0 : ℝ≥0∞) = ∫⁻ u in Set.Ioc (a : ℝ) b, (fun _ ↦ (0 : ℝ≥0∞)) u := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence (fun u ↦ g u ω) (fun n ↦ ?_)
      (fun n ↦ ae_of_all _ fun u ↦ hψle n u ω) hfinω.ne (ae_of_all _ fun u ↦ ?_)
    · refine Finset.measurable_sum _ fun k _ ↦ ?_
      by_cases hω : ω ∈ gridSet X a b n k
      · simp only [Set.indicator_of_mem hω]
        exact (hgu ω).indicator measurableSet_Ioc
      · simp only [Set.indicator_of_notMem hω]
        exact measurable_const
    · by_cases hXu : X u.toNNReal ω ≤ 0
      · have hg0 : g u ω = 0 := by simp [hgdef, hHX _ _ hXu]
        refine tendsto_const_nhds.congr fun n ↦ ?_
        exact (le_antisymm ((hψle n u ω).trans hg0.le) zero_le).symm
      · push Not at hXu
        have hcu : ContinuousAt (fun r : ℝ ↦ X r.toNNReal ω) u :=
          (hc.comp continuous_real_toNNReal).continuousAt
        obtain ⟨δ, hδ, hδX⟩ := Metric.eventually_nhds_iff.1 (hcu.eventually (lt_mem_nhds hXu))
        have hsmall : ∀ᶠ n : ℕ in atTop, ((b : ℝ) - a) / (n + 1) < δ := by
          have : Tendsto (fun n : ℕ ↦ ((b : ℝ) - a) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
            have h2 := (tendsto_const_div_atTop_nhds_zero_nat ((b : ℝ) - a)).comp
              (tendsto_add_atTop_nat 1)
            refine h2.congr fun n ↦ ?_
            simp
          exact this.eventually (gt_mem_nhds hδ)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hsmall] with n hn
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hu : u ∈ Set.Ioc (grid a b n k : ℝ) (grid a b n (k + 1))
        · have hlt : 0 < X (grid a b n k) ω := by
            have h1 := hδX (y := (grid a b n k : ℝ)) (by
              rw [Real.dist_eq, abs_sub_lt_iff]
              have := grid_succ_sub hab n k
              constructor <;> linarith [hu.1, hu.2])
            simpa using h1
          have hω : ω ∉ gridSet X a b n k := fun h ↦ absurd (h k le_rfl) (not_lt.2 hlt.le)
          simp [Set.indicator_of_notMem hω]
        · simp [Set.indicator_of_notMem hu]
  have hfin' : ∫⁻ ω, (∫⁻ u in Set.Ioc (a : ℝ) b, g u ω) ∂P ≠ ∞ := hfin
  have key := tendsto_lintegral_of_dominated_convergence _ hFm (fun n ↦ ae_of_all _ (hB n))
    hfin' hlim
  rw [lintegral_zero] at key
  refine key.congr fun n ↦ ?_
  simp only [hFn]
  rw [lintegral_finsetSum _ fun k _ ↦ (hint _ _).indicator (hGm n k)]

/-- **Locality.** A version of the Itô integral of an integrand that vanishes where `X ≤ 0`
is constant on time intervals on which `X < 0`, almost surely. -/
private theorem ae_locality (hW : IsPreBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {H X Jp : ℝ≥0 → Ω → ℝ} (hH : ∀ t, IsItoApproximable P F H t)
    (hHm : Measurable fun p : ℝ × Ω ↦ H p.1.toNNReal p.2) (hXa : Adapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (X · ω)) (hHX : ∀ u ω, X u ω ≤ 0 → H u ω = 0)
    (hJ : ∀ s, Jp s =ᵐ[P] itoIntegral P F W H s) {a b : ℝ≥0} (hab : a ≤ b) :
    ∀ᵐ ω ∂P, (∀ s, a ≤ s → s ≤ b → X s ω < 0) → Jp b ω = Jp a ω := by
  classical
  have := hW.isGaussianProcess.isProbabilityMeasure
  set I := itoIntegral P F W H with hIdef
  have hXm : ∀ t, Measurable (X t) := fun t ↦ (hXa t).mono (F.le t) le_rfl
  set S : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (n + 1), (gridSet X a b n k).indicator
    (fun ω ↦ I (grid a b n (k + 1)) ω - I (grid a b n k) ω) ω with hSdef
  have hSn : ∀ n, ∫⁻ ω, ‖S n ω‖ₑ ^ 2 ∂P = ∑ k ∈ Finset.range (n + 1),
      ∫⁻ ω, (gridSet X a b n k).indicator
        (fun ω ↦ ∫⁻ u in Set.Ioc (grid a b n k : ℝ) (grid a b n (k + 1)),
          ‖H u.toNNReal ω‖ₑ ^ 2) ω ∂P := fun n ↦
    lintegral_sum_indicator_sq hW hWF hInd hH (grid_mono a b n)
      (measurableSet_gridSet hXa a b n) (n + 1)
  have hfin : ∫⁻ ω, (∫⁻ u in Set.Ioc (a : ℝ) b, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ := by
    have h1 := lintegral_itoIntegral_sq hW hWF hInd (hH b)
    have h2 : ∫⁻ ω, ‖I b ω‖ₑ ^ 2 ∂P ≠ ∞ := by
      rw [lintegral_enorm_sq_eq (memLp_itoIntegral P F W H b)]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top (h1 ▸ h2) (lintegral_mono fun ω ↦ lintegral_mono_set ?_)
    exact Set.Ioc_subset_Ioc_left a.coe_nonneg
  have hlim := tendsto_grid_sum hHm hXm hXc hHX hab hfin
  set Gall : Set Ω := {ω | ∀ n k, k ≤ n + 1 → X (grid a b n k) ω < 0} with hGall
  have hGallm : MeasurableSet Gall := by
    have : Gall = ⋂ n, ⋂ k, ⋂ (_ : k ≤ n + 1), {ω | X (grid a b n k) ω < 0} := by
      ext ω
      simp [hGall]
    rw [this]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun k ↦
      MeasurableSet.iInter fun _ ↦ (hXm _) measurableSet_Iio
  have hgrid : ∀ᵐ ω ∂P, ∀ n k, Jp (grid a b n k) ω = I (grid a b n k) ω := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro k
    exact hJ _
  have hJm : AEMeasurable (fun ω ↦ ‖Jp b ω - Jp a ω‖ₑ ^ 2) P := by
    have hb := (memLp_itoIntegral P F W H b).aestronglyMeasurable.congr (hJ b).symm
    have ha := (memLp_itoIntegral P F W H a).aestronglyMeasurable.congr (hJ a).symm
    exact (hb.sub ha).eNorm.pow_const 2
  have hle : ∀ n, ∫⁻ ω, Gall.indicator (fun ω ↦ ‖Jp b ω - Jp a ω‖ₑ ^ 2) ω ∂P ≤
      ∫⁻ ω, ‖S n ω‖ₑ ^ 2 ∂P := by
    intro n
    refine lintegral_mono_ae ?_
    filter_upwards [hgrid] with ω hω
    by_cases hG : ω ∈ Gall
    · rw [Set.indicator_of_mem hG]
      have hSω : S n ω = Jp b ω - Jp a ω := by
        simp only [hSdef]
        rw [Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem (s := gridSet X a b n k)
          (fun j hj ↦ hG n j (hj.trans (Finset.mem_range.1 hk).le)) _]
        simp only [← hω]
        rw [Finset.sum_range_sub (fun k ↦ Jp (grid a b n k) ω), grid_last hab, grid_zero]
      rw [hSω]
    · rw [Set.indicator_of_notMem hG]
      exact zero_le
  have hzero : ∫⁻ ω, Gall.indicator (fun ω ↦ ‖Jp b ω - Jp a ω‖ₑ ^ 2) ω ∂P = 0 := by
    refine le_antisymm (ge_of_tendsto' hlim fun n ↦ ?_) zero_le
    rw [← hSn]
    exact hle n
  have hae := (lintegral_eq_zero_iff' (hJm.indicator hGallm)).1 hzero
  filter_upwards [hae] with ω hω hneg
  have hG : ω ∈ Gall := fun n k hk ↦
    hneg _ (le_grid a b n k) (grid_le hab hk)
  simp only [Set.indicator_of_mem hG, Pi.zero_apply] at hω
  have : ‖Jp b ω - Jp a ω‖ₑ = 0 := pow_eq_zero_iff two_ne_zero |>.1 hω
  rw [eNorm_eq_zero, sub_eq_zero] at this
  exact this

end Locality

section Pathwise

/-- **Pathwise positivity.** A continuous path `Y` with `Y 0 > 0`, solving
`Y s = c₀ + ∫_0^s (f - η Y) + J s` with `f ≥ 0` and a continuous `J` that is constant on every
rational interval on which `Y < 0`, stays nonnegative. -/
private theorem nonneg_of_locality {f Y J : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) {c₀ η : ℝ} (hY : Continuous Y) (hJ : Continuous J)
    (hid : ∀ s, 0 ≤ s → Y s = c₀ + (∫ u in (0 : ℝ)..s, (f u - η * Y u)) + J s)
    (hY0 : 0 < Y 0)
    (hL : ∀ a b : ℚ, 0 ≤ a → a < b → (∀ s ∈ Set.Icc (a : ℝ) b, Y s < 0) → J b = J a)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Y u := by
  by_contra hneg
  push Not at hneg
  set T := {s : ℝ | 0 ≤ s ∧ s ≤ u ∧ 0 ≤ Y s} with hT
  have hTc : IsClosed T := (isClosed_le continuous_const continuous_id).inter
    ((isClosed_le continuous_id continuous_const).inter (isClosed_le continuous_const hY))
  have hTne : T.Nonempty := ⟨0, le_rfl, hu, hY0.le⟩
  have hTb : BddAbove T := ⟨u, fun s hs ↦ hs.2.1⟩
  set α := sSup T with hα
  have hαT : α ∈ T := hTc.csSup_mem hTne hTb
  have hneg' : ∀ s, α < s → s ≤ u → Y s < 0 := by
    intro s hs hsu
    by_contra h
    push Not at h
    exact absurd (le_csSup hTb ⟨hαT.1.trans hs.le, hsu, h⟩) (not_le.2 hs)
  have hαu : α < u := by
    refine lt_of_le_of_ne hαT.2.1 fun h ↦ ?_
    have := hαT.2.2
    rw [h] at this
    exact absurd this (not_le.2 hneg)
  have hcont : Continuous fun r ↦ f r - η * Y r := hf.sub (continuous_const.mul hY)
  have hJconst : ∀ a : ℚ, α < a → (a : ℝ) < u → ∀ s ∈ Set.Icc (a : ℝ) u, J s = J a := by
    intro a ha hau s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [h]
    by_contra hne
    have hε : 0 < |J s - J a| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨δ, hδ, hδJ⟩ := Metric.continuous_iff.1 hJ s _ hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt h (sub_lt_self s hδ))
    have ha0 : (0 : ℚ) ≤ a := by exact_mod_cast hαT.1.trans ha.le
    have haq : (a : ℝ) < q := (le_max_left _ _).trans_lt hq1
    have hJq : J q = J a := hL a q ha0 (by exact_mod_cast haq) fun r hr ↦
      hneg' r (ha.trans_le hr.1) (hr.2.trans (hq2.le.trans hs.2))
    have hd := hδJ q (by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [le_max_right (a : ℝ) (s - δ)])
    rw [Real.dist_eq, hJq, abs_sub_comm] at hd
    exact lt_irrefl _ hd
  have hmono : ∀ a : ℚ, α < a → (a : ℝ) < u →
      Real.exp (η * a) * Y a ≤ Real.exp (η * u) * Y u := by
    intro a ha hau
    have ha0 : (0 : ℝ) ≤ a := hαT.1.trans ha.le
    have hrep : ∀ s ∈ Set.Icc (a : ℝ) u, Y s = Y a + ∫ r in (a : ℝ)..s, (f r - η * Y r) := by
      intro s hs
      rw [hid s (ha0.trans hs.1), hid a ha0, hJconst a ha hau s hs,
        ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 a)
          (hcont.intervalIntegrable a s)]
      ring
    have hderiv : ∀ x ∈ Set.Ioo (a : ℝ) u, HasDerivAt (fun r ↦ Real.exp (η * r) * Y r)
        (Real.exp (η * x) * f x) x := by
      intro x hx
      have hYd : HasDerivAt Y (f x - η * Y x) x := by
        have h1 : HasDerivAt (fun s ↦ Y a + ∫ r in (a : ℝ)..s, (f r - η * Y r))
            (f x - η * Y x) x :=
          (hcont.integral_hasStrictDerivAt a x).hasDerivAt.const_add _
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
        exact hrep s (Set.Ioo_subset_Icc_self hs)
      have he : HasDerivAt (fun r ↦ Real.exp (η * r)) (Real.exp (η * x) * (η * 1)) x :=
        ((hasDerivAt_id' x).const_mul η).exp
      convert he.mul hYd using 1
      ring
    have hec : Continuous fun r : ℝ ↦ Real.exp (η * r) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hau.le
      (hec.mul hY).continuousOn (fun x hx ↦ (hderiv x hx).hasDerivWithinAt)
      ((hec.mul hf).intervalIntegrable _ _)
    have hnn : 0 ≤ ∫ r in (a : ℝ)..u, Real.exp (η * r) * f r :=
      intervalIntegral.integral_nonneg hau.le fun r hr ↦
        mul_nonneg (Real.exp_pos _).le (hf0 r (ha0.trans hr.1))
    simp only [Pi.mul_apply] at hint
    linarith
  set w : ℝ → ℝ := fun s ↦ Real.exp (η * s) * Y s with hw
  have hwc : Continuous w :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hY
  have hwα : 0 ≤ w α := mul_nonneg (Real.exp_pos _).le hαT.2.2
  have hwu : w u < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hneg
  obtain ⟨δ, hδ, hδw⟩ := Metric.continuous_iff.1 hwc α (w α - w u) (by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right α hδ) hαu)
  have hd := hδw q (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (α + δ) u])
  have hm := hmono q hq1 (hq2.trans_le (min_le_right _ _))
  rw [Real.dist_eq, abs_lt] at hd
  simp only [hw] at hd hwu hwα
  linarith [hd.1]

end Pathwise

section Moments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Fubini on `[0, t] × Ω` under a uniform `L¹` bound. -/
private theorem integral_intervalIntegral_comm [IsFiniteMeasure P] {Z : ℝ → Ω → ℝ}
    (hZm : Measurable fun p : ℝ × Ω ↦ Z p.1 p.2) {t : ℝ} (ht : 0 ≤ t)
    (hZi : ∀ s ∈ Set.Icc 0 t, Integrable (Z s) P) {M : ℝ}
    (hM : ∀ s ∈ Set.Icc 0 t, ∫ ω, |Z s ω| ∂P ≤ M) :
    Integrable (fun ω ↦ ∫ s in (0 : ℝ)..t, Z s ω) P ∧
      ∫ ω, (∫ s in (0 : ℝ)..t, Z s ω) ∂P = ∫ s in (0 : ℝ)..t, ∫ ω, Z s ω ∂P := by
  have hm : Measurable fun p : Ω × ℝ ↦ Z p.2 p.1 := hZm.comp measurable_swap
  have hprod : Integrable (fun p : Ω × ℝ ↦ Z p.2 p.1)
      (P.prod (volume.restrict (Set.Ioc 0 t))) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun s hs ↦ hZi s (Set.Ioc_subset_Icc_self hs)), ?_⟩
    refine Integrable.of_bound ?_ M ?_
    · exact (hm.norm.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simpa [Real.norm_eq_abs] using hM s (Set.Ioc_subset_Icc_self hs)
  simp_rw [intervalIntegral.integral_of_le ht]
  exact ⟨hprod.integral_prod_left, integral_integral_swap hprod⟩

private theorem abs_mul_le_sq_add_sq (x y : ℝ) : |x * y| ≤ x ^ 2 + y ^ 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x| - |y|), abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y]

/-- Cauchy–Schwarz for interval integrals on `[0, t]`. -/
private theorem sq_intervalIntegral_le {g : ℝ → ℝ} (hg : Continuous g) {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, g r) ^ 2 ≤ t * ∫ r in (0 : ℝ)..t, g r ^ 2 := by
  rcases eq_or_lt_of_le ht with h | h
  · simp [← h]
  set c := (∫ r in (0 : ℝ)..t, g r) / t
  have hnn : 0 ≤ ∫ r in (0 : ℝ)..t, (g r - c) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun r _ ↦ sq_nonneg _
  have hexp : ∫ r in (0 : ℝ)..t, (g r - c) ^ 2 =
      (∫ r in (0 : ℝ)..t, g r ^ 2) - 2 * c * (∫ r in (0 : ℝ)..t, g r) + c ^ 2 * t := by
    have e : (fun r ↦ (g r - c) ^ 2) = fun r ↦ (g r ^ 2 - 2 * c * g r) + c ^ 2 := by
      funext r
      ring
    have i1 : IntervalIntegrable (fun r ↦ g r ^ 2 - 2 * c * g r) volume 0 t :=
      ((hg.pow 2).sub (continuous_const.mul hg)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun r ↦ g r ^ 2) volume 0 t := (hg.pow 2).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun r ↦ 2 * c * g r) volume 0 t :=
      (continuous_const.mul hg).intervalIntegrable _ _
    rw [e, intervalIntegral.integral_add i1 intervalIntegrable_const,
      intervalIntegral.integral_sub i2 i3, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hexp] at hnn
  have hc : (∫ r in (0 : ℝ)..t, g r) = c * t := by
    simp only [c]
    field_simp
  rw [hc] at hnn ⊢
  nlinarith [sq_nonneg c, h]

/-- First and second moments of a version of the Itô integral. -/
private theorem moments_of_version (hW : IsPreBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {H : ℝ≥0 → Ω → ℝ} (hH : ∀ t, IsItoApproximable P F H t) {J : ℝ≥0 → Ω → ℝ}
    (hJI : ∀ s, J s =ᵐ[P] itoIntegral P F W H s) :
    (∀ s, MemLp (J s) 2 P) ∧ (∀ s, ∫ ω, J s ω ∂P = 0) ∧
      (∀ s t, s ≤ t → ∫ ω, J t ω * J s ω ∂P = ∫ ω, J s ω ^ 2 ∂P) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  set I := itoIntegral P F W H with hIdef
  have hIL : ∀ s, MemLp (I s) 2 P := fun s ↦ memLp_itoIntegral P F W H s
  have hadapt : ∀ s, StronglyMeasurable[F s] (I s) :=
    (martingale_itoIntegral hW hWF hInd hH).stronglyAdapted
  refine ⟨fun s ↦ (hIL s).ae_eq (hJI s).symm, fun s ↦ ?_, fun s t hst ↦ ?_⟩
  · have h := integral_mul_itoIntegral hW hWF hInd hH (by positivity : (0 : ℝ≥0) ≤ s)
      (stronglyMeasurable_const (b := (1 : ℝ))) (memLp_const 1)
    simp only [one_mul] at h
    rw [integral_congr_ae (hJI s), h, integral_congr_ae (itoIntegral_zero_ae hW hWF hInd (hH 0))]
    simp
  · have h := integral_mul_itoIntegral hW hWF hInd hH hst (hadapt s) (hIL s)
    calc ∫ ω, J t ω * J s ω ∂P = ∫ ω, I s ω * I t ω ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hJI s, hJI t] with ω h1 h2
          rw [h1, h2, mul_comm]
      _ = ∫ ω, I s ω * I s ω ∂P := h
      _ = ∫ ω, J s ω ^ 2 ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hJI s] with ω h1
          rw [h1, sq]

private theorem integral_sq_mono [IsProbabilityMeasure P] {J : ℝ≥0 → Ω → ℝ}
    (hJL : ∀ s, MemLp (J s) 2 P)
    (hcov : ∀ s t, s ≤ t → ∫ ω, J t ω * J s ω ∂P = ∫ ω, J s ω ^ 2 ∂P) {s t : ℝ≥0}
    (hst : s ≤ t) : ∫ ω, J s ω ^ 2 ∂P ≤ ∫ ω, J t ω ^ 2 ∂P := by
  have h := integral_nonneg (μ := P) fun ω ↦ sq_nonneg (J t ω - J s ω)
  have i1 := (hJL t).integrable_sq
  have i2 := (hJL s).integrable_sq
  have i3 : Integrable (fun ω ↦ J t ω * J s ω) P := (hJL t).integrable_mul (hJL s)
  have e : ∫ ω, (J t ω - J s ω) ^ 2 ∂P =
      ∫ ω, J t ω ^ 2 ∂P - 2 * ∫ ω, J t ω * J s ω ∂P + ∫ ω, J s ω ^ 2 ∂P := by
    have i4 : Integrable (fun ω ↦ 2 * (J t ω * J s ω)) P := i3.const_mul 2
    have i5 : Integrable (fun ω ↦ J t ω ^ 2 - 2 * (J t ω * J s ω)) P := i1.sub i4
    have e1 : ∫ ω, (J t ω - J s ω) ^ 2 ∂P =
        ∫ ω, ((J t ω ^ 2 - 2 * (J t ω * J s ω)) + J s ω ^ 2) ∂P := by
      congr 1
      funext ω
      ring
    rw [e1, integral_add i5 i2, integral_sub i1 i4, integral_const_mul]
  rw [e, hcov s t hst] at h
  linarith

/-- Moments of `L t = ∫_0^t e^{η r} J r dr` for a continuous version `J` of the Itô integral. -/
private theorem moments_L [IsProbabilityMeasure P] {J : ℝ≥0 → Ω → ℝ}
    (hJL : ∀ s, MemLp (J s) 2 P) (hJ0 : ∀ s, ∫ ω, J s ω ∂P = 0)
    (hcov : ∀ s t, s ≤ t → ∫ ω, J t ω * J s ω ∂P = ∫ ω, J s ω ^ 2 ∂P)
    (hJc : ∀ ω, Continuous fun s ↦ J s ω) (hJm : ∀ s, Measurable (J s)) (η : ℝ)
    {L : ℝ → Ω → ℝ}
    (hLdef : ∀ s ω, L s ω = ∫ r in (0 : ℝ)..s, Real.exp (η * r) * J r.toNNReal ω)
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (L t) 2 P ∧ ∫ ω, L t ω ∂P = 0 ∧
      ∫ ω, J t.toNNReal ω * L t ω ∂P =
        ∫ r in (0 : ℝ)..t, Real.exp (η * r) * ∫ ω, J r.toNNReal ω ^ 2 ∂P ∧
      ∫ ω, L t ω ^ 2 ∂P = 2 * ∫ s in (0 : ℝ)..t, Real.exp (η * s) *
        ∫ r in (0 : ℝ)..s, Real.exp (η * r) * ∫ ω, J r.toNNReal ω ^ 2 ∂P := by
  set V : ℝ → ℝ := fun r ↦ ∫ ω, J r.toNNReal ω ^ 2 ∂P with hV
  have hVnn : ∀ r, 0 ≤ V r := fun r ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hVmono : ∀ r ∈ Set.Icc 0 t, V r ≤ V t := fun r hr ↦
    integral_sq_mono hJL hcov (Real.toNNReal_le_toNNReal hr.2)
  have hJr : ∀ ω, Continuous fun r : ℝ ↦ J r.toNNReal ω := fun ω ↦
    (hJc ω).comp continuous_real_toNNReal
  have hJj : Measurable fun p : ℝ × Ω ↦ J p.1.toNNReal p.2 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (r : ℝ) ω ↦ J r.toNNReal ω)
      hJr fun r ↦ hJm _
  have hk : ∀ ω, Continuous fun r : ℝ ↦ Real.exp (η * r) * J r.toNNReal ω := fun ω ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hJr ω)
  have hkm : Measurable fun p : ℝ × Ω ↦ Real.exp (η * p.1) * J p.1.toNNReal p.2 :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul hJj
  have hLm : ∀ s, Measurable (L s) := by
    intro s
    have h1 := (hkm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Set.Ioc 0 s)))
    have h2 := (hkm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Set.Ioc s 0)))
    have : L s = fun ω ↦ (∫ r in Set.Ioc 0 s, Real.exp (η * r) * J r.toNNReal ω) -
        ∫ r in Set.Ioc s 0, Real.exp (η * r) * J r.toNNReal ω := by
      funext ω
      rw [hLdef]
      rfl
    rw [this]
    exact h1.measurable.sub h2.measurable
  have hLd : ∀ ω s, HasDerivAt (fun s ↦ L s ω) (Real.exp (η * s) * J s.toNNReal ω) s := by
    intro ω s
    simp_rw [hLdef]
    exact ((hk ω).integral_hasStrictDerivAt 0 s).hasDerivAt
  have hLc : ∀ ω, Continuous fun s ↦ L s ω := fun ω ↦
    continuous_iff_continuousAt.2 fun s ↦ (hLd ω s).continuousAt
  have hLj : Measurable fun p : ℝ × Ω ↦ L p.1 p.2 :=
    measurable_uncurry_of_continuous_of_measurable (u := L) hLc hLm
  have hexp : ∀ r ∈ Set.Icc 0 t, Real.exp (η * r) ≤ Real.exp (|η| * t) := fun r hr ↦
    Real.exp_le_exp.2 (by nlinarith [abs_nonneg η, le_abs_self η, neg_abs_le η, hr.1, hr.2])
  set E := Real.exp (|η| * t) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- second moment bound for `L s`
  have hZ2i : ∀ r ∈ Set.Icc 0 t,
      Integrable (fun ω ↦ (Real.exp (η * r) * J r.toNNReal ω) ^ 2) P := fun r _ ↦ by
    simp_rw [mul_pow]
    exact (hJL _).integrable_sq.const_mul _
  have hZ2b : ∀ r ∈ Set.Icc 0 t,
      ∫ ω, |(Real.exp (η * r) * J r.toNNReal ω) ^ 2| ∂P ≤ E ^ 2 * V t := by
    intro r hr
    simp_rw [abs_pow, sq_abs, mul_pow, integral_const_mul]
    have h1 : Real.exp (η * r) ^ 2 ≤ E ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (hexp r hr) 2
    exact mul_le_mul h1 (hVmono r hr) (hVnn r) (sq_nonneg _)
  have hLsq : ∀ s ∈ Set.Icc 0 t, Integrable (fun ω ↦ L s ω ^ 2) P ∧
      ∫ ω, L s ω ^ 2 ∂P ≤ t * (t * (E ^ 2 * V t)) := by
    intro s hs
    have hsub : ∀ r ∈ Set.Icc 0 s, r ∈ Set.Icc 0 t := fun r hr ↦ ⟨hr.1, hr.2.trans hs.2⟩
    obtain ⟨hi, he⟩ := integral_intervalIntegral_comm (Z := fun r ω ↦
      (Real.exp (η * r) * J r.toNNReal ω) ^ 2) (hkm.pow_const 2) hs.1
      (fun r hr ↦ hZ2i r (hsub r hr)) (fun r hr ↦ hZ2b r (hsub r hr))
    have hpt : ∀ ω, L s ω ^ 2 ≤
        s * ∫ r in (0 : ℝ)..s, (Real.exp (η * r) * J r.toNNReal ω) ^ 2 := fun ω ↦ by
      rw [hLdef]
      exact sq_intervalIntegral_le (hk ω) hs.1
    have hLi : Integrable (fun ω ↦ L s ω ^ 2) P := by
      refine Integrable.mono' (hi.const_mul s) ((hLm s).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt ω
    refine ⟨hLi, ?_⟩
    calc ∫ ω, L s ω ^ 2 ∂P
        ≤ ∫ ω, s * (∫ r in (0 : ℝ)..s, (Real.exp (η * r) * J r.toNNReal ω) ^ 2) ∂P :=
          integral_mono hLi (hi.const_mul s) hpt
      _ = s * ∫ r in (0 : ℝ)..s, ∫ ω, (Real.exp (η * r) * J r.toNNReal ω) ^ 2 ∂P := by
          rw [integral_const_mul, he]
      _ ≤ t * (t * (E ^ 2 * V t)) := by
          have hb : ∫ r in (0 : ℝ)..s, ∫ ω, (Real.exp (η * r) * J r.toNNReal ω) ^ 2 ∂P ≤
              s * (E ^ 2 * V t) := by
            have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
              (C := E ^ 2 * V t)
              (f := fun r ↦ ∫ ω, (Real.exp (η * r) * J r.toNNReal ω) ^ 2 ∂P) (fun r hr ↦ by
                rw [Set.uIoc_of_le hs.1] at hr
                rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
                simpa only [abs_pow, sq_abs] using hZ2b r (hsub r ⟨hr.1.le, hr.2⟩))
            rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hn
            linarith [le_abs_self
              (∫ r in (0 : ℝ)..s, ∫ ω, (Real.exp (η * r) * J r.toNNReal ω) ^ 2 ∂P)]
          have hnn : 0 ≤ ∫ r in (0 : ℝ)..s, ∫ ω, (Real.exp (η * r) * J r.toNNReal ω) ^ 2 ∂P :=
            intervalIntegral.integral_nonneg hs.1 fun r _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
          have h1 : s * ∫ r in (0 : ℝ)..s, ∫ ω, (Real.exp (η * r) * J r.toNNReal ω) ^ 2 ∂P ≤
              s * (s * (E ^ 2 * V t)) := mul_le_mul_of_nonneg_left hb hs.1
          have h2 : s * (s * (E ^ 2 * V t)) ≤ t * (t * (E ^ 2 * V t)) := by
            have := mul_nonneg (sq_nonneg E) (hVnn t)
            have := hs.1
            have := hs.2
            nlinarith [mul_le_mul hs.2 hs.2 hs.1 ht]
          linarith
  have hLL : ∀ s ∈ Set.Icc 0 t, MemLp (L s) 2 P := fun s hs ↦
    (memLp_two_iff_integrable_sq (hLm s).aestronglyMeasurable).2 (hLsq s hs).1
  have hJ1 : ∀ r, Integrable (J r) P := fun r ↦ (hJL r).integrable one_le_two
  have habsJ : ∀ r ∈ Set.Icc 0 t, ∫ ω, |J r.toNNReal ω| ∂P ≤ 1 + V t := by
    intro r hr
    have hi : Integrable (fun ω ↦ 1 + J r.toNNReal ω ^ 2) P :=
      (integrable_const 1).add (hJL _).integrable_sq
    calc ∫ ω, |J r.toNNReal ω| ∂P ≤ ∫ ω, 1 + J r.toNNReal ω ^ 2 ∂P :=
          integral_mono (hJ1 _).abs hi fun ω ↦ by
            nlinarith [sq_abs (J r.toNNReal ω), abs_nonneg (J r.toNNReal ω)]
      _ = 1 + V r := by
          rw [integral_add (integrable_const 1) (hJL _).integrable_sq]
          simp [hV]
      _ ≤ 1 + V t := by linarith [hVmono r hr]
  -- the mean
  have hmean : ∫ ω, L t ω ∂P = 0 := by
    obtain ⟨-, he⟩ := integral_intervalIntegral_comm (Z := fun r ω ↦
      Real.exp (η * r) * J r.toNNReal ω) hkm ht (fun r _ ↦ (hJ1 _).const_mul _)
      (M := E * (1 + V t)) (fun r hr ↦ by
        simp_rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        rw [integral_const_mul]
        exact mul_le_mul (hexp r hr) (habsJ r hr) (integral_nonneg fun _ ↦ abs_nonneg _)
          hE0.le)
    simp_rw [hLdef]
    rw [he]
    simp [integral_const_mul, hJ0]
  -- the cross moment
  have hcross : ∀ s ∈ Set.Icc 0 t, ∫ ω, J s.toNNReal ω * L s ω ∂P =
      ∫ r in (0 : ℝ)..s, Real.exp (η * r) * V r := by
    intro s hs
    have hsub : ∀ r ∈ Set.Icc 0 s, r ∈ Set.Icc 0 t := fun r hr ↦ ⟨hr.1, hr.2.trans hs.2⟩
    have hm : Measurable fun p : ℝ × Ω ↦
        Real.exp (η * p.1) * (J s.toNNReal p.2 * J p.1.toNNReal p.2) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
        (((hJm _).comp measurable_snd).mul hJj)
    obtain ⟨-, he⟩ := integral_intervalIntegral_comm (Z := fun r ω ↦
      Real.exp (η * r) * (J s.toNNReal ω * J r.toNNReal ω)) hm hs.1
      (fun r _ ↦ ((hJL _).integrable_mul (hJL _)).const_mul _)
      (M := E * (V t + V t)) (fun r hr ↦ by
        simp_rw [abs_mul (Real.exp _), abs_of_pos (Real.exp_pos _)]
        rw [integral_const_mul]
        refine mul_le_mul (hexp r (hsub r hr)) ?_ (integral_nonneg fun _ ↦ abs_nonneg _) hE0.le
        calc ∫ ω, |J s.toNNReal ω * J r.toNNReal ω| ∂P
            ≤ ∫ ω, J s.toNNReal ω ^ 2 + J r.toNNReal ω ^ 2 ∂P :=
              integral_mono ((hJL _).integrable_mul (hJL _)).abs
                ((hJL _).integrable_sq.add (hJL _).integrable_sq)
                fun ω ↦ abs_mul_le_sq_add_sq _ _
          _ = V s + V r := integral_add (hJL _).integrable_sq (hJL _).integrable_sq
          _ ≤ V t + V t := add_le_add (hVmono s hs) (hVmono r (hsub r hr)))
    have hpt : (fun ω ↦ J s.toNNReal ω * L s ω) = fun ω ↦
        ∫ r in (0 : ℝ)..s, Real.exp (η * r) * (J s.toNNReal ω * J r.toNNReal ω) := by
      funext ω
      rw [hLdef, ← intervalIntegral.integral_const_mul]
      congr 1
      funext r
      ring
    rw [hpt, he]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hr
    rw [integral_const_mul, hcov _ _ (Real.toNNReal_le_toNNReal hr.2)]
  -- the second moment
  have hsq : ∫ ω, L t ω ^ 2 ∂P = 2 * ∫ s in (0 : ℝ)..t, Real.exp (η * s) *
      ∫ r in (0 : ℝ)..s, Real.exp (η * r) * V r := by
    have hm : Measurable fun p : ℝ × Ω ↦
        2 * Real.exp (η * p.1) * (J p.1.toNNReal p.2 * L p.1 p.2) :=
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_fst))).mul (hJj.mul hLj)
    obtain ⟨-, he⟩ := integral_intervalIntegral_comm (Z := fun s ω ↦
      2 * Real.exp (η * s) * (J s.toNNReal ω * L s ω)) hm ht
      (fun s hs ↦ ((hJL _).integrable_mul (hLL s hs)).const_mul _)
      (M := 2 * E * (V t + t * (t * (E ^ 2 * V t)))) (fun s hs ↦ by
        simp_rw [abs_mul (2 * Real.exp _), abs_mul (2 : ℝ), abs_two,
          abs_of_pos (Real.exp_pos _)]
        rw [integral_const_mul]
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hexp s hs) zero_le_two) ?_
          (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
        calc ∫ ω, |J s.toNNReal ω * L s ω| ∂P
            ≤ ∫ ω, J s.toNNReal ω ^ 2 + L s ω ^ 2 ∂P :=
              integral_mono ((hJL _).integrable_mul (hLL s hs)).abs
                ((hJL _).integrable_sq.add (hLsq s hs).1)
                fun ω ↦ abs_mul_le_sq_add_sq _ _
          _ = V s + ∫ ω, L s ω ^ 2 ∂P := integral_add (hJL _).integrable_sq (hLsq s hs).1
          _ ≤ V t + t * (t * (E ^ 2 * V t)) := add_le_add (hVmono s hs) (hLsq s hs).2)
    have hpt : (fun ω ↦ L t ω ^ 2) = fun ω ↦
        ∫ s in (0 : ℝ)..t, 2 * Real.exp (η * s) * (J s.toNNReal ω * L s ω) := by
      funext ω
      have hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun s ↦ L s ω ^ 2)
          (2 * Real.exp (η * s) * (J s.toNNReal ω * L s ω)) s := fun s _ ↦ by
        convert (hLd ω s).pow 2 using 1
        push_cast
        ring
      have hci : IntervalIntegrable (fun s ↦ 2 * Real.exp (η * s) * (J s.toNNReal ω * L s ω))
          volume 0 t :=
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          continuous_id))).mul ((hJr ω).mul (hLc ω))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci, hLdef 0 ω]
      simp
    rw [hpt, he, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    rw [integral_const_mul, hcross s hs]
    ring
  exact ⟨hLL t ⟨ht, le_rfl⟩, hmean, hcross t ⟨ht, le_rfl⟩, hsq⟩

end Moments

section Assembly

private theorem measurable_intervalIntegral_param {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {g : ℝ → Ω → ℝ} (hg : Measurable fun p : ℝ × Ω ↦ g p.1 p.2) (a b : ℝ) :
    Measurable fun ω ↦ ∫ r in a..b, g r ω := by
  have h1 := hg.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Set.Ioc a b))
  have h2 := hg.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Set.Ioc b a))
  have : (fun ω ↦ ∫ r in a..b, g r ω) = fun ω ↦ (∫ r in Set.Ioc a b, g r ω) -
      ∫ r in Set.Ioc b a, g r ω := by
    funext ω
    rfl
  rw [this]
  exact h1.measurable.sub h2.measurable

/-- **Pathwise variation of constants.** If `Y` is continuous and `m` solves
`m = c₀ + ∫_0^· (f - η m)`, then with `Ĵ = Y - c₀ - ∫_0^· (f - η Y)`,
`Y t = m t + Ĵ t - η e^{-η t} ∫_0^t e^{η r} Ĵ r dr`. -/
private theorem pathwise_rep {f Y m : ℝ → ℝ} (hf : Continuous f) (hY : Continuous Y)
    (hm : Continuous m) {c₀ η : ℝ}
    (hmint : ∀ r, m r = c₀ + ∫ u in (0 : ℝ)..r, (f u - η * m u)) (t : ℝ) :
    Y t = m t + (Y t - c₀ - ∫ u in (0 : ℝ)..t, (f u - η * Y u)) -
      η * Real.exp (-η * t) * ∫ r in (0 : ℝ)..t, Real.exp (η * r) *
        (Y r - c₀ - ∫ u in (0 : ℝ)..r, (f u - η * Y u)) := by
  set Jh : ℝ → ℝ := fun r ↦ Y r - c₀ - ∫ u in (0 : ℝ)..r, (f u - η * Y u) with hJh
  have hXc : Continuous fun r ↦ Y r - m r := hY.sub hm
  set G : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, (Y u - m u) with hG
  have hcY : Continuous fun u ↦ f u - η * Y u := hf.sub (continuous_const.mul hY)
  have hcm : Continuous fun u ↦ f u - η * m u := hf.sub (continuous_const.mul hm)
  have hJX : ∀ r, Jh r = (Y r - m r) + η * G r := by
    intro r
    have e : (∫ u in (0 : ℝ)..r, (f u - η * Y u)) =
        (∫ u in (0 : ℝ)..r, (f u - η * m u)) - η * ∫ u in (0 : ℝ)..r, (Y u - m u) := by
      have i1 : IntervalIntegrable (fun u ↦ f u - η * m u) volume 0 r :=
        hcm.intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun u ↦ η * (Y u - m u)) volume 0 r :=
        (continuous_const.mul hXc).intervalIntegrable _ _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2]
      congr 1
      funext u
      ring
    have hm' := hmint r
    simp only [hJh, hG]
    rw [e]
    linarith
  have hJc : Continuous Jh := (hY.sub continuous_const).sub
    (intervalIntegral.continuous_primitive (fun a b ↦ hcY.intervalIntegrable a b) 0)
  have hec : Continuous fun r : ℝ ↦ Real.exp (η * r) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  set D : ℝ → ℝ := fun r ↦ Real.exp (η * r) * G r -
    ∫ s in (0 : ℝ)..r, Real.exp (η * s) * Jh s with hD
  have hDd : ∀ r, HasDerivAt D 0 r := by
    intro r
    have h1 : HasDerivAt G (Y r - m r) r := (hXc.integral_hasStrictDerivAt 0 r).hasDerivAt
    have h2 : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, Real.exp (η * s) * Jh s)
        (Real.exp (η * r) * Jh r) r := ((hec.mul hJc).integral_hasStrictDerivAt 0 r).hasDerivAt
    have he : HasDerivAt (fun r ↦ Real.exp (η * r)) (Real.exp (η * r) * (η * 1)) r :=
      ((hasDerivAt_id' r).const_mul η).exp
    refine ((he.mul h1).sub h2).congr_deriv ?_
    rw [hJX r]
    ring
  have hD0 : D t = D 0 :=
    is_const_of_deriv_eq_zero (fun x ↦ (hDd x).differentiableAt) (fun x ↦ (hDd x).deriv) t 0
  have hD0' : D 0 = 0 := by simp [hD, hG]
  rw [hD0'] at hD0
  have hexp : Real.exp (-η * t) * Real.exp (η * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hGt : η * Real.exp (-η * t) * ∫ s in (0 : ℝ)..t, Real.exp (η * s) * Jh s = η * G t := by
    have h := sub_eq_zero.1 hD0
    rw [← h]
    calc η * Real.exp (-η * t) * (Real.exp (η * t) * G t)
        = η * (Real.exp (-η * t) * Real.exp (η * t)) * G t := by ring
      _ = η * G t := by rw [hexp, mul_one]
  have hgoal : (∫ r in (0 : ℝ)..t, Real.exp (η * r) *
      (Y r - c₀ - ∫ u in (0 : ℝ)..r, (f u - η * Y u))) =
      ∫ s in (0 : ℝ)..t, Real.exp (η * s) * Jh s := rfl
  have hJXt := hJX t
  simp only [hJh] at hJXt
  rw [hgoal, hGt]
  linarith

/-- The variance curve of square-root noise as an iterated integral. -/
private theorem sqrtVariance_eq_aux {f : ℝ → ℝ} (hf : Continuous f) (σ η c₀ : ℝ)
    {V Λ : ℝ → ℝ} (hV : ∀ r, V r = σ ^ 2 * ∫ u in (0 : ℝ)..r, meanCurve η c₀ f u)
    (hΛ : ∀ s, Λ s = ∫ r in (0 : ℝ)..s, Real.exp (η * r) * V r) (t : ℝ) :
    V t - 2 * (η * Real.exp (-η * t)) * Λ t +
        (η * Real.exp (-η * t)) ^ 2 * (2 * ∫ s in (0 : ℝ)..t, Real.exp (η * s) * Λ s) =
      sqrtVariance σ η c₀ f t := by
  obtain ⟨hm0, hmd, -⟩ := meanCurve_ode hf η c₀
  set m := meanCurve η c₀ f with hmdef
  have hmc : Continuous m := continuous_iff_continuousAt.2 fun t ↦ (hmd t).continuousAt
  have hVe : V = fun r ↦ σ ^ 2 * ∫ u in (0 : ℝ)..r, m u := funext hV
  have hVd : ∀ x, HasDerivAt V (σ ^ 2 * m x) x := fun x ↦ by
    rw [hVe]
    exact ((hmc.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul _
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun x ↦ (hVd x).continuousAt
  have hec : Continuous fun r : ℝ ↦ Real.exp (η * r) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hΛe : Λ = fun s ↦ ∫ r in (0 : ℝ)..s, Real.exp (η * r) * V r := funext hΛ
  have hΛd : ∀ x, HasDerivAt Λ (Real.exp (η * x) * V x) x := fun x ↦ by
    rw [hΛe]
    exact ((hec.mul hVc).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hΛc : Continuous Λ := continuous_iff_continuousAt.2 fun x ↦ (hΛd x).continuousAt
  have hKd : ∀ x, HasDerivAt (fun s ↦ ∫ s in (0 : ℝ)..s, Real.exp (η * s) * Λ s)
      (Real.exp (η * x) * Λ x) x := fun x ↦
    ((hec.mul hΛc).integral_hasStrictDerivAt 0 x).hasDerivAt
  set y : ℝ → ℝ := fun t ↦ (V t - 2 * (η * Real.exp (-η * t)) * Λ t +
      (η * Real.exp (-η * t)) ^ 2 * (2 * ∫ s in (0 : ℝ)..t, Real.exp (η * s) * Λ s)) +
    m t ^ 2 with hy
  have hy0 : y 0 = c₀ ^ 2 := by simp [hy, hV, hΛ, hm0]
  have hyd : ∀ x, HasDerivAt y (-2 * η * y x + (2 * f x + σ ^ 2) * m x) x := by
    intro x
    have he : HasDerivAt (fun r ↦ Real.exp (-η * r)) (Real.exp (-η * x) * (-η * 1)) x :=
      ((hasDerivAt_id' x).const_mul (-η)).exp
    have hc := he.const_mul η
    have h := (((hVd x).sub ((hc.const_mul 2).mul (hΛd x))).add
      ((hc.mul hc).mul ((hKd x).const_mul 2))).add ((hmd x).mul (hmd x))
    have hE : Real.exp (-η * x) * Real.exp (η * x) = 1 := by
      rw [← Real.exp_add]
      simp
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · simp only [hy, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      ring
    · simp only [hy, Pi.mul_apply]
      linear_combination (-2 * η * V x + 2 * η ^ 2 * Real.exp (-η * x) * Λ x) * hE
  have := (sqrtSecondMoment_ode hf σ η c₀).2.2 y hy0 hyd t
  simp only [hy] at this
  linarith

end Assembly

/-- **Mean and variance of the square-root-noise biomarker SDE.** Let `W` be a Brownian motion
under the probability measure `P` (`IsBrownianReal`), adapted to the filtration `F`, with every
increment `W t - W s`, `s ≤ t`, independent of `F s`. Let `f` be continuous with `f t ≥ 0` for
`t ≥ 0`, let `c₀ > 0`, and let `η` and `σ` be real. If `C` solves
`dC = (f(t) - η C) dt + σ √C dW`, `C 0 = c₀` (`IsSolutionFrom` with `g y = σ √y`, started at
time `0`), then at every time `t` the level `C t` is square integrable, its mean is
`meanCurve η c₀ f t` and its variance is `sqrtVariance σ η c₀ f t`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 5, Eq. (8), and Appendix B.1.5,
Eq. (B30). -/
public theorem squareRoot_moments {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (η σ : ℝ) {C : ℝ≥0 → Ω → ℝ} (hC : IsSolutionFrom P F W f η (fun y ↦ σ * √y) 0 c₀ C)
    (t : ℝ≥0) :
    MemLp (C t) 2 P ∧ ∫ ω, C t ω ∂P = meanCurve η c₀ f t ∧
      variance (C t) P = sqrtVariance σ η c₀ f t
    := by
  classical
  obtain ⟨hCp, hCc, hH, hC0, hCeq⟩ := hC
  have hWp := hW.toIsPreBrownianReal
  set H : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ * √(C s ω) with hHdef
  set I := itoIntegral P F W H with hIdef
  obtain ⟨hm0, hmd, -⟩ := meanCurve_ode hf η c₀
  set m := meanCurve η c₀ f with hmdef
  have hmc : Continuous m := continuous_iff_continuousAt.2 fun t ↦ (hmd t).continuousAt
  have hmint : ∀ r, m r = c₀ + ∫ u in (0 : ℝ)..r, (f u - η * m u) := by
    intro r
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hmd x)
      ((hf.sub (continuous_const.mul hmc)).intervalIntegrable 0 r), hm0]
    ring
  have hmnn : ∀ u, 0 ≤ u → 0 ≤ m u := by
    intro u hu
    simp only [hmdef, meanCurve]
    exact add_nonneg (mul_nonneg hc₀.le (Real.exp_pos _).le)
      (intervalIntegral.integral_nonneg hu fun s hs ↦
        mul_nonneg (hf0 s hs.1) (Real.exp_pos _).le)
  have hCm : Measurable fun p : ℝ × Ω ↦ C p.1.toNNReal p.2 :=
    IsProgressive.measurable_toNNReal hCp
  have hCa : Adapted F C := IsProgressive.adapted hCp
  -- the exceptional set of discontinuous paths
  set N := toMeasurable P {ω | ¬Continuous fun s ↦ C s ω} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [← measure_eq_zero_iff_ae_notMem, hN, measure_toMeasurable]
    exact ae_iff.1 hCc
  have hNc : ∀ ω, ω ∉ N → Continuous fun s ↦ C s ω := fun ω hω ↦ by
    by_contra h
    exact hω (subset_toMeasurable P {ω | ¬Continuous fun s ↦ C s ω}
      (show ω ∈ {ω | ¬Continuous fun s ↦ C s ω} from h))
  -- a continuous version of the Itô integral
  set J0 : ℝ≥0 → Ω → ℝ := fun t ω ↦
    C t ω - c₀ - ∫ u in (0 : ℝ)..t, (f u - η * C u.toNNReal ω) with hJ0def
  set J : ℝ≥0 → Ω → ℝ := fun t ↦ Nᶜ.indicator (J0 t) with hJdef
  have hJeq : ∀ t ω, ω ∉ N → J t ω = J0 t ω := fun t ω hω ↦ Set.indicator_of_mem hω _
  have hgm : Measurable fun p : ℝ × Ω ↦ f p.1 - η * C p.1.toNNReal p.2 :=
    (hf.measurable.comp measurable_fst).sub (measurable_const.mul hCm)
  have hJ0m : ∀ t, Measurable (J0 t) := fun t ↦
    (((hCa t).mono (F.le t) le_rfl).sub measurable_const).sub
      (measurable_intervalIntegral_param hgm 0 t)
  have hJm : ∀ t, Measurable (J t) := fun t ↦ (hJ0m t).indicator hNm.compl
  have hJc : ∀ ω, Continuous fun s ↦ J s ω := by
    intro ω
    by_cases hω : ω ∈ N
    · have : (fun s ↦ J s ω) = fun _ ↦ 0 :=
        funext fun s ↦ Set.indicator_of_notMem (fun h : ω ∈ Nᶜ ↦ h hω) _
      rw [this]
      exact continuous_const
    · have hc := hNc ω hω
      have hg : Continuous fun u : ℝ ↦ f u - η * C u.toNNReal ω :=
        hf.sub (continuous_const.mul (hc.comp continuous_real_toNNReal))
      have : (fun s ↦ J s ω) = fun s ↦
          C s ω - c₀ - ∫ u in (0 : ℝ)..(s : ℝ), (f u - η * C u.toNNReal ω) :=
        funext fun s ↦ hJeq s ω hω
      rw [this]
      exact (hc.sub continuous_const).sub ((intervalIntegral.continuous_primitive
        (fun a b ↦ hg.intervalIntegrable a b) 0).comp NNReal.continuous_coe)
  have hJI : ∀ t, J t =ᵐ[P] I t := by
    intro t
    filter_upwards [hNae, hCeq t (by positivity), itoIntegral_zero_ae hWp hWF hInd (hH 0)]
      with ω hω h1 h2
    rw [hJeq t ω hω]
    simp only [NNReal.coe_zero] at h1
    simp only [hJ0def]
    have h2' : I 0 ω = 0 := h2
    rw [h1, h2']
    ring
  obtain ⟨hJL, hJ0, hcov⟩ := moments_of_version hWp hWF hInd hH hJI
  -- nonnegativity of the solution
  have hHm : Measurable fun p : ℝ × Ω ↦ H p.1.toNNReal p.2 :=
    measurable_const.mul (Real.continuous_sqrt.measurable.comp hCm)
  have hHX : ∀ u ω, C u ω ≤ 0 → H u ω = 0 := fun u ω h ↦ by
    simp [hHdef, Real.sqrt_eq_zero'.2 h]
  have hloc : ∀ a b : ℚ, ∀ᵐ ω ∂P, 0 ≤ a → a < b →
      (∀ s, (a : ℝ).toNNReal ≤ s → s ≤ (b : ℝ).toNNReal → C s ω < 0) →
        J (b : ℝ).toNNReal ω = J (a : ℝ).toNNReal ω := by
    intro a b
    by_cases hab : (a : ℝ).toNNReal ≤ (b : ℝ).toNNReal
    · filter_upwards [ae_locality hWp hWF hInd hH hHm hCa hCc hHX hJI hab]
        with ω hω _ _ hneg
      exact hω hneg
    · exact ae_of_all _ fun ω _ hlt ↦
        absurd (Real.toNNReal_le_toNNReal (by exact_mod_cast hlt.le)) hab
  have hloc' : ∀ᵐ ω ∂P, ∀ a b : ℚ, 0 ≤ a → a < b →
      (∀ s, (a : ℝ).toNNReal ≤ s → s ≤ (b : ℝ).toNNReal → C s ω < 0) →
        J (b : ℝ).toNNReal ω = J (a : ℝ).toNNReal ω := by
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    exact hloc a
  have hnn : ∀ᵐ ω ∂P, ∀ s, 0 ≤ C s ω := by
    filter_upwards [hloc', hNae, hC0 0 le_rfl] with ω hL hω h0 s
    have hc := hNc ω hω
    have hYc : Continuous fun r : ℝ ↦ C r.toNNReal ω := hc.comp continuous_real_toNNReal
    have hJr : Continuous fun r : ℝ ↦ J r.toNNReal ω := (hJc ω).comp continuous_real_toNNReal
    have hid : ∀ r : ℝ, 0 ≤ r → C r.toNNReal ω =
        c₀ + (∫ u in (0 : ℝ)..r, (f u - η * C u.toNNReal ω)) + J r.toNNReal ω := by
      intro r hr
      rw [hJeq _ ω hω]
      simp only [hJ0def, Real.coe_toNNReal r hr]
      ring
    have hY0 : 0 < C (0 : ℝ).toNNReal ω := by
      rw [Real.toNNReal_zero, h0]
      exact hc₀
    have hL' : ∀ a b : ℚ, 0 ≤ a → a < b → (∀ s ∈ Set.Icc (a : ℝ) b, C s.toNNReal ω < 0) →
        J (b : ℝ).toNNReal ω = J (a : ℝ).toNNReal ω := by
      intro a b ha hab hneg
      refine hL a b ha hab fun s hs1 hs2 ↦ ?_
      have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
      have hb' : (0 : ℝ) ≤ b := ha'.trans (by exact_mod_cast hab.le)
      have h := hneg s ⟨Real.toNNReal_le_iff_le_coe.1 hs1,
        (Real.le_toNNReal_iff_coe_le hb').1 hs2⟩
      rwa [Real.toNNReal_coe] at h
    have := nonneg_of_locality (Y := fun r ↦ C r.toNNReal ω) (J := fun r ↦ J r.toNNReal ω)
      hf hf0 hYc hJr hid hY0 hL' s.coe_nonneg
    rwa [Real.toNNReal_coe] at this
  -- the time integral `L` of `J`
  set L : ℝ → Ω → ℝ := fun s ω ↦ ∫ r in (0 : ℝ)..s, Real.exp (η * r) * J r.toNNReal ω
    with hLdef
  -- pathwise representation
  have hrep : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, C t ω = m t + J t ω - η * Real.exp (-η * t) * L t ω := by
    intro t
    filter_upwards [hNae] with ω hω
    have hc := hNc ω hω
    have h := pathwise_rep (Y := fun r ↦ C r.toNNReal ω) hf (hc.comp continuous_real_toNNReal)
      hmc hmint (t : ℝ)
    simp only [Real.toNNReal_coe] at h
    have hJt : J t ω = C t ω - c₀ - ∫ u in (0 : ℝ)..(t : ℝ), (f u - η * C u.toNNReal ω) :=
      hJeq t ω hω
    have hLt : L t ω = ∫ r in (0 : ℝ)..(t : ℝ), Real.exp (η * r) *
        (C r.toNNReal ω - c₀ - ∫ u in (0 : ℝ)..r, (f u - η * C u.toNNReal ω)) := by
      simp only [hLdef]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le t.coe_nonneg] at hr
      rw [hJeq _ ω hω]
      simp only [hJ0def, Real.coe_toNNReal r hr.1]
    rw [hJt, hLt]
    exact h
  -- first moments at every time
  have hmom : ∀ t : ℝ≥0, MemLp (C t) 2 P ∧ ∫ ω, C t ω ∂P = m t := by
    intro t
    obtain ⟨hLL, hL0, -, -⟩ :=
      moments_L hJL hJ0 hcov hJc hJm η (L := L) (fun _ _ ↦ rfl) t.coe_nonneg
    have hm1 : MemLp (fun ω ↦ m t + J t ω) 2 P := (memLp_const _).add (hJL t)
    have hm2 : MemLp (fun ω ↦ η * Real.exp (-η * t) * L t ω) 2 P := hLL.const_mul _
    have hmem : MemLp (fun ω ↦ m t + J t ω - η * Real.exp (-η * t) * L t ω) 2 P := hm1.sub hm2
    have hrepe : C t =ᵐ[P] fun ω ↦ m t + J t ω - η * Real.exp (-η * t) * L t ω := hrep t
    refine ⟨hmem.ae_eq hrepe.symm, ?_⟩
    have i1 : Integrable (fun ω ↦ m t + J t ω) P := hm1.integrable one_le_two
    have i2 : Integrable (fun ω ↦ η * Real.exp (-η * t) * L t ω) P := hm2.integrable one_le_two
    rw [integral_congr_ae hrepe, integral_sub i1 i2,
      integral_add (integrable_const _) ((hJL t).integrable one_le_two), integral_const_mul,
      hL0, hJ0]
    simp
  -- the second moment of `J`
  have hV : ∀ t : ℝ≥0, ∫ ω, J t ω ^ 2 ∂P = σ ^ 2 * ∫ u in (0 : ℝ)..t, m u := by
    intro t
    have h1 : ∫ ω, J t ω ^ 2 ∂P = ∫ ω, I t ω ^ 2 ∂P :=
      integral_congr_ae (by filter_upwards [hJI t] with ω h; rw [h])
    have h2 := lintegral_enorm_sq_eq (memLp_itoIntegral P F W H t)
    have h3 := lintegral_itoIntegral_sq hWp hWF hInd (hH t)
    have hHj : Measurable fun p : Ω × ℝ ↦ ‖H p.2.toNNReal p.1‖ₑ ^ 2 :=
      ((hHm.comp measurable_swap).eNorm).pow_const 2
    have h4 : ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P =
        ∫⁻ u in Set.Ioc (0 : ℝ) t, ∫⁻ ω, ‖H u.toNNReal ω‖ₑ ^ 2 ∂P :=
      lintegral_lintegral_swap hHj.aemeasurable
    have h5 : ∫⁻ u in Set.Ioc (0 : ℝ) t, ∫⁻ ω, ‖H u.toNNReal ω‖ₑ ^ 2 ∂P =
        ∫⁻ u in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (σ ^ 2 * m u) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hCi := (hmom u.toNNReal).1.integrable one_le_two
      have hmu := (hmom u.toNNReal).2
      rw [Real.coe_toNNReal u hu.1.le] at hmu
      rw [← hmu, ← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal (hCi.const_mul _) ?_]
      · refine lintegral_congr_ae ?_
        filter_upwards [hnn] with ω hω
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        simp only [hHdef]
        rw [mul_pow, Real.sq_sqrt (hω _)]
      · filter_upwards [hnn] with ω hω
        exact mul_nonneg (sq_nonneg _) (hω _)
    have h6 : ∫⁻ u in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (σ ^ 2 * m u) =
        ENNReal.ofReal (σ ^ 2 * ∫ u in (0 : ℝ)..t, m u) := by
      rw [← ofReal_integral_eq_lintegral_ofReal, intervalIntegral.integral_of_le t.coe_nonneg,
        integral_const_mul]
      · exact ((continuous_const.mul hmc).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      · exact (ae_restrict_iff' measurableSet_Ioc).2
          (ae_of_all _ fun u hu ↦ mul_nonneg (sq_nonneg _) (hmnn u hu.1.le))
    rw [h1]
    have hnn' : 0 ≤ ∫ ω, I t ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hnn'' : 0 ≤ σ ^ 2 * ∫ u in (0 : ℝ)..t, m u := mul_nonneg (sq_nonneg _)
      (intervalIntegral.integral_nonneg t.coe_nonneg fun u hu ↦ hmnn u hu.1)
    rw [← ENNReal.ofReal_eq_ofReal_iff hnn' hnn'', ← h2, h3, h4, h5, h6]
  -- conclusion
  obtain ⟨hCL, hCmean⟩ := hmom t
  refine ⟨hCL, hCmean, ?_⟩
  obtain ⟨hLL, -, hJLt, hL2⟩ :=
    moments_L hJL hJ0 hcov hJc hJm η (L := L) (fun _ _ ↦ rfl) t.coe_nonneg
  simp only [Real.toNNReal_coe] at hJLt
  set c := η * Real.exp (-η * t) with hc
  rw [variance_eq_integral hCL.aestronglyMeasurable.aemeasurable, hCmean]
  have hvar : ∫ ω, (C t ω - m t) ^ 2 ∂P = ∫ ω, J t ω ^ 2 ∂P -
      2 * c * ∫ ω, J t ω * L t ω ∂P + c ^ 2 * ∫ ω, L t ω ^ 2 ∂P := by
    have e1 : ∫ ω, (C t ω - m t) ^ 2 ∂P =
        ∫ ω, ((J t ω ^ 2 - 2 * c * (J t ω * L t ω)) + c ^ 2 * L t ω ^ 2) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hrep t] with ω h
      rw [h]
      ring
    have i1 := (hJL t).integrable_sq
    have i2 : Integrable (fun ω ↦ 2 * c * (J t ω * L t ω)) P :=
      ((hJL t).integrable_mul hLL).const_mul _
    have i3 : Integrable (fun ω ↦ c ^ 2 * L t ω ^ 2) P := hLL.integrable_sq.const_mul _
    have i4 : Integrable (fun ω ↦ J t ω ^ 2 - 2 * c * (J t ω * L t ω)) P := i1.sub i2
    rw [e1, integral_add i4 i3, integral_sub i1 i2, integral_const_mul,
      integral_const_mul]
  rw [hvar, hL2, hJLt, hV t]
  have hVJ : ∀ r, 0 ≤ r → ∫ ω, J r.toNNReal ω ^ 2 ∂P = σ ^ 2 * ∫ u in (0 : ℝ)..r, m u :=
    fun r hr ↦ by rw [hV, Real.coe_toNNReal r hr]
  have hΛ : ∀ s, 0 ≤ s → ∫ r in (0 : ℝ)..s, Real.exp (η * r) * ∫ ω, J r.toNNReal ω ^ 2 ∂P =
      ∫ r in (0 : ℝ)..s, Real.exp (η * r) * (σ ^ 2 * ∫ u in (0 : ℝ)..r, m u) := fun s hs ↦
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le hs] at hr
      simp only [hVJ r hr.1]
  have hK : ∫ s in (0 : ℝ)..t, Real.exp (η * s) *
        ∫ r in (0 : ℝ)..s, Real.exp (η * r) * ∫ ω, J r.toNNReal ω ^ 2 ∂P =
      ∫ s in (0 : ℝ)..t, Real.exp (η * s) *
        ∫ r in (0 : ℝ)..s, Real.exp (η * r) * (σ ^ 2 * ∫ u in (0 : ℝ)..r, m u) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le t.coe_nonneg] at hs
      simp only [hΛ s hs.1]
  rw [hΛ t t.coe_nonneg, hK]
  exact sqrtVariance_eq_aux hf σ η c₀ (V := fun r ↦ σ ^ 2 * ∫ u in (0 : ℝ)..r, m u)
    (Λ := fun s ↦ ∫ r in (0 : ℝ)..s, Real.exp (η * r) * (σ ^ 2 * ∫ u in (0 : ℝ)..r, m u))
    (fun _ ↦ rfl) (fun _ ↦ rfl) t

end WantedExt.Biology.CancerGenomics.BiomarkerSheddingSDEWanted
