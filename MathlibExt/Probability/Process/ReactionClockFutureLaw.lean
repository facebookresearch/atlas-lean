/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionClockMeasurable
public import MathlibExt.Probability.Process.ReactionRectangleObservable

/-! # The law of drivers restarted at an actual reaction clock cut -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal BigOperators MeasureTheory

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory PoissonStoppingLine

-- Measurability of the observed reaction history. Its initial input, state evaluations, clock
-- readings, and stopped count-path evaluations are all measurable.
--
-- Source: derived here using jointly measurable evaluation of the state and measurable right-hand
-- evaluations of the drivers.
theorem measurable_observedReactionHistory {ι Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {N : ι → ℝ≥0 → Ω → ℕ} (hm : ∀ i t, Measurable (N i t))
    {I : Ω → Fin d → ℤ} (hI : Measurable I)
    {X : Ω → ℝ≥0 → Fin d → ℝ} (hX : Measurable (Function.uncurry X))
    {r : ι → (Fin d → ℝ) → ℝ≥0} (hr : ∀ i, Measurable (r i)) (T : ℝ≥0) :
    Measurable (observedReactionHistory N I X r T) := by
  apply hI.prodMk
  apply Measurable.of_eval
  intro t
  have hXt : Measurable (fun ω ↦ X ω t.val) :=
    hX.comp (measurable_id.prodMk (measurable_const (a := t.val)))
  have hτ (i : ι) : Measurable (fun ω ↦ intensityClock (r i ∘ X ω) 0 t.val) :=
    measurable_intensityClock_of_eval hX (hr i) 0 t.val
  refine hXt.prodMk ((Measurable.of_eval hτ).prodMk
    (Measurable.of_eval fun i ↦ Measurable.of_eval fun v ↦ ?_))
  exact PoissonProcess.measurable_readAt.comp
    ((Measurable.of_eval (hm i)).prodMk ((hτ i).min measurable_const))

/-- **Joint Poisson future at the accumulated reaction clocks.** On a probability space,
let $(N_i)_i$ be finitely many mutually independent unit-rate Poisson count paths, with
measurable evaluations and almost surely right-continuous paths. A measurable initial state
$I\in\mathbb Z^d$ is independent of the full driver array. Fix $T\geq 0$, measurable rates
$r_i:\mathbb R^d\to[0,\infty)$, and increments $\zeta_i\in\mathbb Z^d$. Suppose $X$ is
jointly measurable in sample and time, is almost surely right-continuous, and almost surely
has integrable rates along its trajectory on $[0,T]$. Define
$c_i(u)=\int_0^u r_i(X(v))\,dv$, and suppose almost surely at every $u\in[0,T]$,
$X(u)=I+\sum_i N_i(c_i(u))\zeta_i$.

The shifted counts $N_i(c_i(T)+t)-N_i(c_i(T))$ for $t\geq 0$ have the product of the
original count-path laws. They are independent of the joint observations of $I$ and, at
each $u\in[0,T]$, $X(u)$, all $c_i(u)$, and all $N_i(\min(c_i(u),v))$ for $v\geq 0$.
These arrays carry their evaluation sigma-algebras; count differences use truncated subtraction.

Source: derived here from the rectangular Poisson future law. -/
theorem hasLaw_future_at_reaction_clocks {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {N : ι → ℝ≥0 → Ω → ℕ}
    (hN : ∀ i, IsPoissonProcess (N i) 1 P) (hm : ∀ i t, Measurable (N i t))
    (hi : iIndepFun (fun i ω t ↦ N i t ω) P)
    (hR : ∀ᵐ ω ∂P, ∀ i, IsRightContinuous (fun t ↦ N i t ω))
    {I : Ω → Fin d → ℤ} (hI : Measurable I) (hInd : IndepFun I (fun ω i t ↦ N i t ω) P)
    {X : Ω → ℝ≥0 → Fin d → ℝ} (hX : Measurable (Function.uncurry X))
    (r : ι → (Fin d → ℝ) → ℝ≥0) (hr : ∀ i, Measurable (r i)) (ζ : ι → Fin d → ℤ)
    (T : ℝ≥0)
    (hpath : ∀ᵐ ω ∂P,
      IsRightContinuous (X ω) ∧
      (∀ i, IntegrableOn (fun t : ℝ ↦ (r i (X ω t.toNNReal) : ℝ)) (Icc 0 (T : ℝ))) ∧
      ∀ t ∈ Icc 0 T, X ω t = integerVector d (I ω) +
        ∑ i, N i (intensityClock (r i ∘ X ω) 0 t) ω • integerVector d (ζ i)) :
    let H := observedReactionHistory N I X r T
    let V (ω : Ω) := future N (fun i ↦ intensityClock (r i ∘ X ω) 0 T) ω
    HasLaw V (driversLaw P N) P ∧ IndepFun H V P := by
  intro H V
  let τ (ω : Ω) (i : ι) := intensityClock (r i ∘ X ω) 0 T
  have hτ : Measurable τ := Measurable.of_eval fun i ↦
    measurable_intensityClock_of_eval hX (hr i) 0 T
  have hz : ∀ᵐ ω ∂P, ∀ i, N i 0 ω = 0 := ae_all_iff.mpr fun i ↦ (hN i).ae_zero
  have hmono : ∀ᵐ ω ∂P, ∀ i, Monotone (fun t ↦ N i t ω) :=
    ae_all_iff.mpr fun i ↦ (hN i).ae_monotone
  have hH : Measurable H := measurable_observedReactionHistory hm hI hX hr T
  have hfactor (C : Set ((Fin d → ℤ) × (Iic T → ReactionReadings ι d))) (hC : MeasurableSet C) :
      AEMeasurable V P ∧ ∀ A, MeasurableSet A → P (H ⁻¹' C ∩ V ⁻¹' A) =
        P (H ⁻¹' C) * driversLaw P N A := by
    have he (u : ι → ℝ≥0) :
        MeasurableSet[historyUpToNull P (rectanglePastWithInitial I N u)]
          (H ⁻¹' C ∩ {ω | τ ω ≤ u}) := by
      exact ae_rectangle_and_history_observable N r ζ I X T u (by
        filter_upwards [hmono, hR, hz, hpath] with ω hmω hRω hzω hw
        exact ⟨hmω, hRω, hzω, hw.1, hw.2⟩) hC
    exact future_aemeasurable_and_factor_at_ae_stopping_line hI hInd hN hm hi hR hτ (hH hC) he
  obtain ⟨hmV, h⟩ := hfactor Set.univ MeasurableSet.univ
  have hl : HasLaw V (driversLaw P N) P := by
    refine ⟨hmV, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply_of_aemeasurable hmV hA]
    simpa only [preimage_univ, univ_inter, measure_univ, one_mul] using h A hA
  refine ⟨hl, indepFun_iff_measure_inter_preimage_eq_mul.mpr fun C A hC hA ↦ ?_⟩
  have hA' : P (V ⁻¹' A) = driversLaw P N A := hl.measure_eq (p := (· ∈ A)) hA
  rw [hA']
  exact (hfactor C hC).2 A hA

end ProbabilityTheory.ReactionTimeChange
