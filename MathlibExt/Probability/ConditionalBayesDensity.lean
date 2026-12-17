/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Conditional expectation after an absolutely continuous change of measure

The two almost-everywhere equalities use different measures. The product under the original
law uses a version measurable for the original conditioning σ-field, not an arbitrary version
under the new law. Completing the new law allows the augmented σ-field to contain even subsets
of its null sets that are not measurable for the original ambient σ-field.
-/

open MeasureTheory Set Filter

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}

private lemma condExp_density_mul {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hac : Q ≪ P)
    {H : Ω → ℝ} (hH : Integrable H Q) :
    let D := fun ω ↦ (Q.rnDeriv P ω).toReal
    P[D * H | m] =ᵐ[P] P[D | m] * Q[H | m] := by
  intro D
  let Y := Q[H | m]
  have hDY : Integrable (D * Y) P := (integrable_toReal_rnDeriv_mul_iff hac).2 integrable_condExp
  have hDH : Integrable (D * H) P := (integrable_toReal_rnDeriv_mul_iff hac).2 hH
  have heq : P[D * Y | m] =ᵐ[P] P[D * H | m] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hm hDH
    · exact fun _ _ _ ↦ integrable_condExp.integrableOn
    · intro s hs _
      rw [setIntegral_condExp hm hDY hs]
      change (∫ ω in s, (Q.rnDeriv P ω).toReal * Y ω ∂P) =
        ∫ ω in s, (Q.rnDeriv P ω).toReal * H ω ∂P
      rw [setIntegral_toReal_rnDeriv_mul hac (hm _ hs),
        setIntegral_toReal_rnDeriv_mul hac (hm _ hs)]
      exact setIntegral_condExp hm hH hs
    · exact stronglyMeasurable_condExp.aestronglyMeasurable
  exact heq.symm.trans (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hDY
    Measure.integrable_toReal_rnDeriv)

private lemma augmented_version {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [IsProbabilityMeasure Q] {H : Ω → ℝ} (hmeas : Measurable[mΩ] H) (hH : Integrable H Q) :
    Q[H | m] =ᵐ[Q.completion] Q.completion[H | eventuallyMeasurableSpace m (ae Q)] := by
  let mc := eventuallyMeasurableSpace mΩ (ae Q)
  let ma := eventuallyMeasurableSpace m (ae Q)
  have hmc : mΩ ≤ mc := le_eventuallyMeasurableSpace
  have hma : ma ≤ mc := fun s ⟨t, ht, he⟩ ↦ ⟨t, hm t ht, he⟩
  let Qc : @Measure Ω mc := Q.completion
  have htrim : Qc.trim hmc = Q := by
    exact @Measure.ext Ω mΩ _ _ fun s hs ↦ (trim_measurableSet_eq hmc hs).trans rfl
  have htransfer (f : Ω → ℝ) (hf : StronglyMeasurable[mΩ] f) (s : Set Ω)
      (hs : MeasurableSet[mΩ] s) : (∫ x in s, f x ∂Qc) = ∫ x in s, f x ∂Q := by
    rw [setIntegral_trim hmc hf hs, htrim]
  have hI (f : Ω → ℝ) (hf : Integrable f Q) : Integrable f Qc := by
    apply integrable_of_integrable_trim hmc
    rwa [htrim]
  have : IsProbabilityMeasure Qc := ⟨show Q univ = 1 from measure_univ⟩
  change Q[H | m] =ᵐ[Qc] Qc[H | ma]
  apply ae_eq_condExp_of_forall_setIntegral_eq hma (hI _ hH)
  · exact fun _ _ _ ↦ (hI _ integrable_condExp).integrableOn
  · rintro s ⟨t, ht, he⟩ _
    have he' : s =ᵐ[Qc] t := he
    rw [setIntegral_congr_set (f := Q[H | m]) he', setIntegral_congr_set (f := H) he',
      htransfer _ (stronglyMeasurable_condExp.mono hm) _ (hm _ ht),
      htransfer _ hmeas.stronglyMeasurable _ (hm _ ht), setIntegral_condExp hm hH ht]
  · have hle : m ≤ ma := le_eventuallyMeasurableSpace
    exact (stronglyMeasurable_condExp.mono hle).aestronglyMeasurable

/-- **Conditional Bayes formula under an absolutely continuous change of measure.**
Let $Q\ll P$, $L_\infty=dQ/dP$, and $L_t=E_P[L_\infty\mid\mathcal F_t]$. For a measurable,
$Q$-integrable real payoff $H$, the $\mathcal F_t$-measurable version $Y_t=E_Q[H\mid\mathcal F_t]$
is also a version of the conditional expectation for the augmentation of $\mathcal F_t$ by all
$Q$-null sets. Then $E_P[L_\infty H\mid\mathcal F_t]=L_tY_t$ $P$-almost surely.

Source: Collin-Dufresne, Goldstein and Hugonnier, *A General Formula for Valuing Defaultable
Securities*, [Appendix A, Lemma A.3, p. 1402](https://www.epfl.ch/labs/sfi-jh/wp-content/uploads/2019/07/formula.pdf#page=26).
The fixed-time identity does not require right continuity or completeness of the filtration. -/
public theorem condExp_bayes_density {ι : Type*} [Preorder ι] (ℱ : Filtration ι mΩ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hac : Q ≪ P)
    {H : Ω → ℝ} (hmeas : Measurable[mΩ] H) (hH : Integrable H Q) (t : ι) :
    let D := fun ω ↦ (Q.rnDeriv P ω).toReal
    let L := P[D | ℱ t]
    let Y := Q[H | ℱ t]
    StronglyMeasurable[ℱ t] Y ∧
      (Y =ᵐ[Q.completion] Q.completion[H | eventuallyMeasurableSpace (ℱ t) (ae Q)]) ∧
      (P[D * H | ℱ t] =ᵐ[P] L * Y) :=
  ⟨stronglyMeasurable_condExp, augmented_version (ℱ.le t) hmeas hH,
    condExp_density_mul (ℱ.le t) hac hH⟩

end ProbabilityTheory
