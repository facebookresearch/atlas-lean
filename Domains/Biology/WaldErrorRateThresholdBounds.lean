/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.SequentialAnalysis
import Mathlib.Tactic.Linarith
import MathlibExt.Probability.Statistics.WaldInequalities

/-!
# Wald error-rate threshold bounds for the sequential probability ratio test

For Wald's sequential probability ratio test of two distinct mutually absolutely continuous
probability laws with log-boundaries `a < 0 < b` and almost-sure termination under both laws,
the Type I and Type II error probabilities `α, β ∈ (0, 1)` satisfy
`α ≤ e ^ (-b) * (1 - β)` and `β ≤ e ^ a * (1 - α)`, equivalently
`e ^ b ≤ (1 - β) / α` and `β / (1 - α) ≤ e ^ a`, hence `α + β < 1`.
When the stopped log-likelihood ratio equals one of the two boundaries almost surely under
each law (zero overshoot), both bounds are equalities and the boundaries are the stated
logarithms.

## Main statements

* `WantedExt.Biology.WaldErrorRateThresholdBoundsWanted.sprt_errorRate_threshold_bounds`:
  the bounds above, proved from Wald's inequalities
  (`MeasureTheory.sprt_acceptZero_le`, `MeasureTheory.sprt_acceptOne_ge`) and the fact that
  the two acceptance events partition the observation space up to the null set where the test
  never stops. The zero-overshoot equalities redo the change-of-measure computation of the
  inequalities with the stopped likelihood ratio known exactly on each slice.

## References

* A. Wald, "Sequential tests of statistical hypotheses", Annals of Mathematical
  Statistics 16(2) (1945), 117–186, §3, https://doi.org/10.1214/aoms/1177731118
* R. Bogacz, E. Brown, J. Moehlis, P. Holmes and J. D. Cohen, "The physics of optimal decision
  making: a formal analysis of models of performance in two-alternative forced-choice tasks",
  Psychological Review 113(4) (2006), 700–765, Appendix A, "Thresholds for the SPRT",
  Eqs. (A7)–(A9), https://doi.org/10.1037/0033-295X.113.4.700
-/

@[expose] public section

namespace Domains.Biology.WaldErrorRateThresholdBounds

open MeasureTheory

/-- The Radon–Nikodym derivative `dP₁/dP₀` is positive and finite at every coordinate,
`P₀ ^ ℕ`-almost surely. -/
private theorem sprt_ae_rnDeriv_coord {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (h₀₁ : P₀ ≪ P₁) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀),
      ∀ i, 0 < P₁.rnDeriv P₀ (ω i) ∧ P₁.rnDeriv P₀ (ω i) < ⊤ := by
  have h1 : ∀ᵐ x ∂P₀, 0 < P₁.rnDeriv P₀ x ∧ P₁.rnDeriv P₀ x < ⊤ :=
    (Measure.rnDeriv_pos' h₀₁).and (Measure.rnDeriv_lt_top P₁ P₀)
  refine ae_all_iff.mpr fun i => ?_
  exact ae_of_ae_map (μ := Measure.infinitePi fun _ : ℕ => P₀) (f := fun ω : ℕ → X => ω i)
    (p := fun x => 0 < P₁.rnDeriv P₀ x ∧ P₁.rnDeriv P₀ x < ⊤)
    (measurable_pi_apply i).aemeasurable
    (by rw [Measure.infinitePi_map_eval (fun _ : ℕ => P₀) i]; exact h1)

/-- The likelihood ratio of the first `n` observations is `e ^ Λₙ` when every coordinate
derivative is positive and finite. -/
private theorem sprt_prod_rnDeriv_eq {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁)
    (n : ℕ) {ω : ℕ → X}
    (hω : ∀ i, 0 < P₁.rnDeriv P₀ (ω i) ∧ P₁.rnDeriv P₀ (ω i) < ⊤) :
    ∏ i ∈ Finset.range n, P₁.rnDeriv P₀ (ω i) =
      ENNReal.ofReal (Real.exp (llrSum P₀ P₁ h₁₀ h₀₁ n ω)) := by
  rw [llrSum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos : 0 < (P₁.rnDeriv P₀ (ω i)).toReal :=
    ENNReal.toReal_pos (hω i).1.ne' (hω i).2.ne
  rw [llr, Real.exp_log hpos, ENNReal.ofReal_toReal (hω i).2.ne]

/-- Stopping in finite time lands in one of the two acceptance events: the stopped
log-likelihood ratio lies in `Iic a ∪ Ici b` by the hitting-time property. -/
private theorem sprt_mem_accept_of_lt_top {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁)
    (a b : ℝ) (ω : ℕ → X)
    (hlt : sprtTime P₀ P₁ h₁₀ h₀₁ a b ω < ⊤) :
    ω ∈ sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b ∪ sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b := by
  have hne : sprtTime P₀ P₁ h₁₀ h₀₁ a b ω ≠ ⊤ := lt_top_iff_ne_top.mp hlt
  have hset : llrSum P₀ P₁ h₁₀ h₀₁ (sprtTime P₀ P₁ h₁₀ h₀₁ a b ω).untopA ω ∈
      Set.Iic a ∪ Set.Ici b :=
    hittingAfter_mem_set_of_ne_top (u := llrSum P₀ P₁ h₁₀ h₀₁)
      (s := Set.Iic a ∪ Set.Ici b) (n := 1) hne
  rw [Set.mem_union, Set.mem_Iic, Set.mem_Ici] at hset
  have hN : ((sprtTime P₀ P₁ h₁₀ h₀₁ a b ω).untopA : WithTop ℕ) =
      sprtTime P₀ P₁ h₁₀ h₀₁ a b ω := by
    rw [WithTop.untopA_eq_untop hne]
    exact WithTop.coe_untop _ _
  rw [Set.mem_union]
  rcases hset with hle | hge
  · exact Or.inl ⟨_, hN.symm, hle⟩
  · exact Or.inr ⟨_, hN.symm, hge⟩

/-- The two acceptance events partition the observation space under almost-sure termination:
for a probability law under which the SPRT stops almost surely, their probabilities sum
to one. The events are measurable as countable unions of finite-time slices, disjoint since
`a < b`, and cover everything but the null set where the test never stops. -/
private theorem sprt_measure_accept_add {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁)
    (a b : ℝ) (hab : a < b) {μ : Measure (ℕ → X)} [IsProbabilityMeasure μ]
    (hFin : ∀ᵐ ω ∂μ, sprtTime P₀ P₁ h₁₀ h₀₁ a b ω < ⊤) :
    μ (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b) + μ (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b) = 1 := by
  have hA0 : MeasurableSet (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b) := by
    have hU : sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b =
        ⋃ (n : ℕ), ({ω | sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = n} ∩
          (llrSum P₀ P₁ h₁₀ h₀₁ n) ⁻¹' Set.Iic a) := by
      ext ω
      simp [sprtAcceptZero]
    rw [hU]
    refine MeasurableSet.iUnion fun n => (observationFiltration X).le n _ ?_
    exact ((isStoppingTime_sprtTime P₀ P₁ h₁₀ h₀₁ a b).measurableSet_eq n).inter
      (adapted_llrSum P₀ P₁ h₁₀ h₀₁ n measurableSet_Iic)
  have hA1 : MeasurableSet (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b) := by
    have hU : sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b =
        ⋃ (n : ℕ), ({ω | sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = n} ∩
          (llrSum P₀ P₁ h₁₀ h₀₁ n) ⁻¹' Set.Ici b) := by
      ext ω
      simp [sprtAcceptOne]
    rw [hU]
    refine MeasurableSet.iUnion fun n => (observationFiltration X).le n _ ?_
    exact ((isStoppingTime_sprtTime P₀ P₁ h₁₀ h₀₁ a b).measurableSet_eq n).inter
      (adapted_llrSum P₀ P₁ h₁₀ h₀₁ n measurableSet_Ici)
  have hdisj : Disjoint (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b)
      (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b) := by
    refine Set.disjoint_left.mpr fun ω h1 h0 => ?_
    simp only [sprtAcceptOne, sprtAcceptZero, Set.mem_ofPred_eq] at h1 h0
    obtain ⟨n, hn, hge⟩ := h1
    obtain ⟨m, hm, hle⟩ := h0
    have hnm : n = m := by
      have hcast : (n : WithTop ℕ) = (m : WithTop ℕ) := hn.symm.trans hm
      exact_mod_cast hcast
    subst hnm
    exact (not_le_of_gt hab) (le_trans hge hle)
  have hnull : μ {ω | sprtTime P₀ P₁ h₁₀ h₀₁ a b ω < ⊤}ᶜ = 0 := mem_ae_iff.mp hFin
  have hsub : (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b ∪ sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b)ᶜ ⊆
      {ω | sprtTime P₀ P₁ h₁₀ h₀₁ a b ω < ⊤}ᶜ := by
    intro ω hmem
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union] at hmem ⊢
    intro hlt
    have hmem' := sprt_mem_accept_of_lt_top P₀ P₁ h₁₀ h₀₁ a b ω hlt
    rw [Set.mem_union] at hmem'
    exact hmem (hmem'.elim Or.inr Or.inl)
  have hnullU : μ (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b ∪
      sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b)ᶜ = 0 := measure_mono_null hsub hnull
  have hadd : μ (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b ∪ sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b) +
      μ (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b ∪ sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b)ᶜ =
      μ Set.univ :=
    measure_add_measure_compl (hA1.union hA0)
  rw [hnullU, add_zero, measure_univ] at hadd
  rwa [measure_union hdisj hA0] at hadd

/-- Under zero overshoot, Wald's inequality on the acceptance of the null hypothesis is an
equality: on each slice where the test stops, the likelihood ratio equals `e ^ a` almost
surely, so the change of measure integrates to `e ^ a` times the `P₀` probability. -/
private theorem sprt_acceptZero_eq {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁)
    (a b : ℝ) (hab : a < b)
    (hZero : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), ∀ n : ℕ,
      sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = (n : WithTop ℕ) →
        llrSum P₀ P₁ h₁₀ h₀₁ n ω = a ∨ llrSum P₀ P₁ h₁₀ h₀₁ n ω = b) :
    Measure.infinitePi (fun _ : ℕ => P₁) (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b) =
      ENNReal.ofReal (Real.exp a) *
        Measure.infinitePi (fun _ : ℕ => P₀) (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b) := by
  set E : ℕ → Set (ℕ → X) := fun n =>
    {ω | sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = n} ∩ (llrSum P₀ P₁ h₁₀ h₀₁ n) ⁻¹' Set.Iic a with hEdef
  have hU : sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b = ⋃ n, E n := by
    ext ω
    simp [sprtAcceptZero, hEdef]
  have hEn : ∀ n, MeasurableSet[observationFiltration X n] (E n) := fun n =>
    ((isStoppingTime_sprtTime P₀ P₁ h₁₀ h₀₁ a b).measurableSet_eq n).inter
      (adapted_llrSum P₀ P₁ h₁₀ h₀₁ n measurableSet_Iic)
  have hEm : ∀ n, MeasurableSet (E n) := fun n => (observationFiltration X).le n _ (hEn n)
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro n m hnm
    refine Set.disjoint_left.mpr fun ω h1 h2 => hnm ?_
    have hcast := h1.1.symm.trans h2.1
    exact_mod_cast hcast
  have hcoord := sprt_ae_rnDeriv_coord P₀ P₁ h₀₁
  have hn : ∀ n, Measure.infinitePi (fun _ : ℕ => P₁) (E n) =
      ENNReal.ofReal (Real.exp a) * Measure.infinitePi (fun _ : ℕ => P₀) (E n) := by
    intro n
    rw [infinitePi_apply_eq_setLIntegral_prod_rnDeriv P₀ P₁ h₁₀ n (hEn n), ← setLIntegral_const]
    refine lintegral_congr_ae ((ae_restrict_iff' (hEm n)).mpr ?_)
    filter_upwards [hcoord, hZero] with ω hω hz hmem
    rw [sprt_prod_rnDeriv_eq P₀ P₁ h₁₀ h₀₁ n hω]
    have hle : llrSum P₀ P₁ h₁₀ h₀₁ n ω ≤ a := hmem.2
    rcases hz n hmem.1 with h | h
    · rw [h]
    · exfalso
      rw [h] at hle
      exact (not_le_of_gt hab) hle
  rw [hU, measure_iUnion hdisj hEm, measure_iUnion hdisj hEm, ← ENNReal.tsum_mul_left]
  exact tsum_congr hn

/-- Under zero overshoot, Wald's inequality on the acceptance of the alternative is an
equality: on each slice where the test stops, the likelihood ratio equals `e ^ b` almost
surely, so the change of measure integrates to `e ^ b` times the `P₀` probability. -/
private theorem sprt_acceptOne_eq {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁)
    (a b : ℝ) (hab : a < b)
    (hZero : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), ∀ n : ℕ,
      sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = (n : WithTop ℕ) →
        llrSum P₀ P₁ h₁₀ h₀₁ n ω = a ∨ llrSum P₀ P₁ h₁₀ h₀₁ n ω = b) :
    Measure.infinitePi (fun _ : ℕ => P₁) (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b) =
      ENNReal.ofReal (Real.exp b) *
        Measure.infinitePi (fun _ : ℕ => P₀) (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b) := by
  set E : ℕ → Set (ℕ → X) := fun n =>
    {ω | sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = n} ∩ (llrSum P₀ P₁ h₁₀ h₀₁ n) ⁻¹' Set.Ici b with hEdef
  have hU : sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b = ⋃ n, E n := by
    ext ω
    simp [sprtAcceptOne, hEdef]
  have hEn : ∀ n, MeasurableSet[observationFiltration X n] (E n) := fun n =>
    ((isStoppingTime_sprtTime P₀ P₁ h₁₀ h₀₁ a b).measurableSet_eq n).inter
      (adapted_llrSum P₀ P₁ h₁₀ h₀₁ n measurableSet_Ici)
  have hEm : ∀ n, MeasurableSet (E n) := fun n => (observationFiltration X).le n _ (hEn n)
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro n m hnm
    refine Set.disjoint_left.mpr fun ω h1 h2 => hnm ?_
    have hcast := h1.1.symm.trans h2.1
    exact_mod_cast hcast
  have hcoord := sprt_ae_rnDeriv_coord P₀ P₁ h₀₁
  have hn : ∀ n, Measure.infinitePi (fun _ : ℕ => P₁) (E n) =
      ENNReal.ofReal (Real.exp b) * Measure.infinitePi (fun _ : ℕ => P₀) (E n) := by
    intro n
    rw [infinitePi_apply_eq_setLIntegral_prod_rnDeriv P₀ P₁ h₁₀ n (hEn n), ← setLIntegral_const]
    refine lintegral_congr_ae ((ae_restrict_iff' (hEm n)).mpr ?_)
    filter_upwards [hcoord, hZero] with ω hω hz hmem
    rw [sprt_prod_rnDeriv_eq P₀ P₁ h₁₀ h₀₁ n hω]
    have hge : b ≤ llrSum P₀ P₁ h₁₀ h₀₁ n ω := hmem.2
    rcases hz n hmem.1 with h | h
    · exfalso
      rw [h] at hge
      exact (not_le_of_gt hab) hge
    · rw [h]
  rw [hU, measure_iUnion hdisj hEm, measure_iUnion hdisj hEm, ← ENNReal.tsum_mul_left]
  exact tsum_congr hn

-- The pinned statement binds the zero-overshoot hypotheses under a `∀`, whose names the
-- unused-variables linter flags however the proof refers to them; silenced here only.
set_option linter.unusedVariables false in
/-- Wald's SPRT error-rate threshold bounds for distinct mutually absolutely continuous
probability laws, with log-boundaries `a < 0 < b` and almost-sure termination under both laws.
Here the observations are i.i.d., as in `sprtTime`; terminal-event probabilities use the
infinite product observation laws. The acceptance events include finite stopping.
For Type I and Type II errors `α, β ∈ (0, 1)`, the bounds hold in both error-probability and
reciprocal-threshold form, and `α + β < 1`. If the stopped log-likelihood equals one of the
two boundaries almost surely under each law, both bounds are equalities and the boundaries
are the stated logarithms. This is the exact zero-overshoot case; no limiting process is assumed.

Sources: A. Wald, "Sequential tests of statistical hypotheses", Annals of Mathematical
Statistics 16(2) (1945), 117–186, §3, https://doi.org/10.1214/aoms/1177731118;
R. Bogacz, E. Brown, J. Moehlis, P. Holmes and J. D. Cohen, "The physics of optimal decision
making: a formal analysis of models of performance in two-alternative forced-choice tasks",
Psychological Review 113(4) (2006), 700–765, Appendix A, "Thresholds for the SPRT",
Eqs. (A7)–(A9), https://doi.org/10.1037/0033-295X.113.4.700. -/
public theorem sprt_errorRate_threshold_bounds
    {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hDistinct : P₀ ≠ P₁) (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁)
    (a b : ℝ) (ha : a < 0) (hb : 0 < b)
    (hFinite₀ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀),
      sprtTime P₀ P₁ h₁₀ h₀₁ a b ω < ⊤)
    (hFinite₁ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₁),
      sprtTime P₀ P₁ h₁₀ h₀₁ a b ω < ⊤)
    (α β : ℝ)
    (hα : α = (Measure.infinitePi (fun _ : ℕ => P₀)).real
      (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b))
    (hβ : β = (Measure.infinitePi (fun _ : ℕ => P₁)).real
      (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b))
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    α ≤ Real.exp (-b) * (1 - β) ∧
    β ≤ Real.exp a * (1 - α) ∧
    Real.exp b ≤ (1 - β) / α ∧
    β / (1 - α) ≤ Real.exp a ∧
    α + β < 1 ∧
    (∀ (hZero₀ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀),
        ∀ n : ℕ, sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = (n : WithTop ℕ) →
          llrSum P₀ P₁ h₁₀ h₀₁ n ω = a ∨ llrSum P₀ P₁ h₁₀ h₀₁ n ω = b)
      (hZero₁ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₁),
        ∀ n : ℕ, sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = (n : WithTop ℕ) →
          llrSum P₀ P₁ h₁₀ h₀₁ n ω = a ∨ llrSum P₀ P₁ h₁₀ h₀₁ n ω = b),
      α = Real.exp (-b) * (1 - β) ∧
      β = Real.exp a * (1 - α) ∧
      b = Real.log ((1 - β) / α) ∧
      a = Real.log (β / (1 - α)))
    := by
  have hab : a < b := lt_trans ha hb
  have h1α : 0 < 1 - α := by linarith
  have h1β : 0 < 1 - β := by linarith
  have hsum₀ : Measure.infinitePi (fun _ : ℕ => P₀) (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b) +
      Measure.infinitePi (fun _ : ℕ => P₀) (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b) = 1 :=
    sprt_measure_accept_add P₀ P₁ h₁₀ h₀₁ a b hab hFinite₀
  have hsum₁ : Measure.infinitePi (fun _ : ℕ => P₁) (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b) +
      Measure.infinitePi (fun _ : ℕ => P₁) (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b) = 1 :=
    sprt_measure_accept_add P₀ P₁ h₁₀ h₀₁ a b hab hFinite₁
  have hα' : α =
      (Measure.infinitePi (fun _ : ℕ => P₀) (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b)).toReal := hα
  have hβ' : β =
      (Measure.infinitePi (fun _ : ℕ => P₁) (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b)).toReal := hβ
  have hre0 : (Measure.infinitePi (fun _ : ℕ => P₀)
      (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b)).toReal = 1 - α := by
    have h := congrArg ENNReal.toReal hsum₀
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_one, ← hα'] at h
    linarith
  have hre1 : (Measure.infinitePi (fun _ : ℕ => P₁)
      (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b)).toReal = 1 - β := by
    have h := congrArg ENNReal.toReal hsum₁
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_one, ← hβ'] at h
    linarith
  have hA1₀ : Measure.infinitePi (fun _ : ℕ => P₀) (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b) =
      ENNReal.ofReal α := by
    rw [hα']
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hA0₀ : Measure.infinitePi (fun _ : ℕ => P₀) (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b) =
      ENNReal.ofReal (1 - α) := by
    rw [← hre0]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hA1₁ : Measure.infinitePi (fun _ : ℕ => P₁) (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b) =
      ENNReal.ofReal (1 - β) := by
    rw [← hre1]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hA0₁ : Measure.infinitePi (fun _ : ℕ => P₁) (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b) =
      ENNReal.ofReal β := by
    rw [hβ']
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hβle : β ≤ Real.exp a * (1 - α) := by
    have h := sprt_acceptZero_le h₁₀ h₀₁ a b
    rw [hA0₁, hA0₀, ← ENNReal.ofReal_mul (Real.exp_pos a).le] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos a).le h1α.le)).mp h
  have hea_le : Real.exp b * α ≤ 1 - β := by
    have h := sprt_acceptOne_ge h₁₀ h₀₁ a b
    rw [hA1₀, hA1₁, ← ENNReal.ofReal_mul (Real.exp_pos b).le] at h
    exact (ENNReal.ofReal_le_ofReal_iff h1β.le).mp h
  have hαle : α ≤ Real.exp (-b) * (1 - β) := by
    have hpos : 0 < Real.exp b := Real.exp_pos b
    have hdiv : α ≤ (1 - β) / Real.exp b := (le_div_iff₀ hpos).mpr (by
      rw [mul_comm]
      exact hea_le)
    calc α ≤ (1 - β) / Real.exp b := hdiv
      _ = Real.exp (-b) * (1 - β) := by rw [div_eq_mul_inv, Real.exp_neg, mul_comm]
  refine ⟨hαle, hβle, ?_, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ hα₀).mpr hea_le
  · exact (div_le_iff₀ h1α).mpr hβle
  · have hea1 : Real.exp a < 1 := Real.exp_lt_one_iff.mpr ha
    have heb1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : Real.exp (-b) * (1 - β) < 1 - β :=
      calc Real.exp (-b) * (1 - β) < 1 * (1 - β) := mul_lt_mul_of_pos_right heb1 h1β
        _ = 1 - β := one_mul _
    have h2 : Real.exp a * (1 - α) < 1 - α :=
      calc Real.exp a * (1 - α) < 1 * (1 - α) := mul_lt_mul_of_pos_right hea1 h1α
        _ = 1 - α := one_mul _
    linarith
  · intro hZero₀ hZero₁
    -- Both change-of-measure integrals below are against `P₀ ^ ℕ`, so only `hZero₀` is needed.
    have hA0eq := sprt_acceptZero_eq P₀ P₁ h₁₀ h₀₁ a b hab hZero₀
    rw [hA0₁, hA0₀] at hA0eq
    have hβeq : β = Real.exp a * (1 - α) := by
      have h := congrArg ENNReal.toReal hA0eq
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ₀.le,
        ENNReal.toReal_ofReal (Real.exp_pos a).le, ENNReal.toReal_ofReal h1α.le] using h
    have hA1eq := sprt_acceptOne_eq P₀ P₁ h₁₀ h₀₁ a b hab hZero₀
    rw [hA1₁, hA1₀] at hA1eq
    have h1βeq : 1 - β = Real.exp b * α := by
      have h := congrArg ENNReal.toReal hA1eq
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1β.le,
        ENNReal.toReal_ofReal (Real.exp_pos b).le, ENNReal.toReal_ofReal hα₀.le] using h
    have hαeq : α = Real.exp (-b) * (1 - β) := by
      have hpos : 0 < Real.exp b := Real.exp_pos b
      have hdiv : α = (1 - β) / Real.exp b := by
        rw [eq_div_iff hpos.ne']
        rw [mul_comm]
        exact h1βeq.symm
      rw [hdiv, div_eq_mul_inv, Real.exp_neg, mul_comm]
    have hb_log : b = Real.log ((1 - β) / α) := by
      have hdiv : (1 - β) / α = Real.exp b := by
        rw [div_eq_iff hα₀.ne']
        exact h1βeq
      rw [hdiv, Real.log_exp]
    have ha_log : a = Real.log (β / (1 - α)) := by
      have hdiv : β / (1 - α) = Real.exp a := by
        rw [div_eq_iff h1α.ne']
        exact hβeq
      rw [hdiv, Real.log_exp]
    exact ⟨hαeq, hβeq, hb_log, ha_log⟩

end Domains.Biology.WaldErrorRateThresholdBounds
