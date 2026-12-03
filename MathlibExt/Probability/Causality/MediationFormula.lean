/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import MathlibExt.Probability.Causality.Standardization

/-!
# The mediation formula for natural direct and indirect effects

`mediation_formula` identifies the natural direct effect and the indirect effect `TE - NDE`.
The latter fixes exposure at the destination level: it is the negative of Pearl's (2001)
indirect effect for the reverse transition, not Pearl's indirect effect for the forward one.

The exposure levels are compared at fixed values, not summed over; only the mediator and
covariate value types need to be finite. We assume measurable singletons in the exposure,
mediator and covariate value types so their level sets are measurable.

The earlier wanted declaration omitted those singleton instances from its elaborated type.
With an indiscrete exposure space, independence from the exposure is vacuous even when the
potential outcome differs across exposure levels, so that statement was false.

The proof partitions each nested mean by covariate and potential mediator levels. Conditional
independence factors each cell integral and identifies the factors as the observed conditional
mean and observed mediator probability.

## References

* J. Pearl, *Direct and indirect effects*, UAI (2001), pp. 411–420, Theorem 2 (identification)
  and Theorem 3, eq. (23) (decomposition), [arXiv:1301.2300](https://arxiv.org/abs/1301.2300).
* T. J. VanderWeele and S. Vansteelandt, *Conceptual issues concerning mediation, interventions
  and composition*, Statistics and Its Interface 2 (2009), pp. 458–460 and eq. (5),
  [doi:10.4310/SII.2009.v2.n4.a7](https://doi.org/10.4310/SII.2009.v2.n4.a7).
-/

@[expose] public section

-- The definitions keep their original names: they are the targets of the existing article links.
namespace WantedExt.Probability.Statistics.MediationFormulaWanted

open MeasureTheory ProbabilityTheory

variable {Ω 𝒳 ℳ 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [Fintype ℳ] [MeasurableSpace ℳ] [Fintype 𝒵] [MeasurableSpace 𝒵]

/-- **Observed mediator.** The observed mediator `M = M(X)`. -/
def observedMediator (X : Ω → 𝒳) (Mpot : 𝒳 → Ω → ℳ) (ω : Ω) : ℳ :=
  Mpot (X ω) ω

/-- **Observed outcome.** The observed outcome `Y = Y(X, M(X))`. -/
def observedOutcome (X : Ω → 𝒳) (Mpot : 𝒳 → Ω → ℳ) (Ypot : 𝒳 → ℳ → Ω → ℝ) (ω : Ω) : ℝ :=
  Ypot (X ω) (observedMediator X Mpot ω) ω

/-- **Mean of a nested potential outcome.** The mean `E[Y(x, M(x'))]`. -/
noncomputable def nestedMean (μ : Measure Ω) (Mpot : 𝒳 → Ω → ℳ) (Ypot : 𝒳 → ℳ → Ω → ℝ)
    (x x' : 𝒳) : ℝ :=
  ∫ ω, Ypot x (Mpot x' ω) ω ∂μ

/-- **Observed conditional mean outcome.** The observed conditional mean
`E[Y | X = x, M = m, Z = z]`. -/
noncomputable def condMeanOutcome (μ : Measure Ω) (X : Ω → 𝒳) (Mpot : 𝒳 → Ω → ℳ)
    (Ypot : 𝒳 → ℳ → Ω → ℝ) (Z : Ω → 𝒵) (x : 𝒳) (m : ℳ) (z : 𝒵) : ℝ :=
  ∫ ω, observedOutcome X Mpot Ypot ω
    ∂(μ[|X ⁻¹' {x} ∩ observedMediator X Mpot ⁻¹' {m} ∩ Z ⁻¹' {z}])

/-- **Observed conditional mediator probability.** The observed conditional probability
`P(M = m | X = x, Z = z)`. -/
noncomputable def condProbMediator (μ : Measure Ω) (X : Ω → 𝒳) (Mpot : 𝒳 → Ω → ℳ)
    (Z : Ω → 𝒵) (m : ℳ) (x : 𝒳) (z : 𝒵) : ℝ :=
  μ.real (observedMediator X Mpot ⁻¹' {m} ∩ X ⁻¹' {x} ∩ Z ⁻¹' {z}) /
    μ.real (X ⁻¹' {x} ∩ Z ⁻¹' {z})

end WantedExt.Probability.Statistics.MediationFormulaWanted

namespace MathlibExt.Probability.Causality

open MeasureTheory ProbabilityTheory WantedExt.Probability.Statistics.MediationFormulaWanted

variable {Ω 𝒳 ℳ 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [Fintype ℳ] [MeasurableSpace ℳ] [Fintype 𝒵] [MeasurableSpace 𝒵]

private theorem setIntegral_preimage_eq_mul {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {ν : Measure Ω} {f : Ω → ℝ} {V : Ω → α}
    (hf : Measurable f) (hV : Measurable V) (h : IndepFun f V ν) (v : α) :
    ∫ ω in V ⁻¹' {v}, f ω ∂ν = (∫ ω, f ω ∂ν) * ν.real (V ⁻¹' {v}) := by
  classical
  let I : α → ℝ := ({v} : Set α).indicator 1
  have hI : Measurable I := measurable_const.indicator (measurableSet_singleton v)
  have hs : MeasurableSet (V ⁻¹' {v}) := hV (measurableSet_singleton v)
  have hi : IndepFun f (I ∘ V) ν := h.comp measurable_id hI
  have hIndicator : (V ⁻¹' {v}).indicator (1 : Ω → ℝ) = I ∘ V := by
    funext ω
    by_cases hv : V ω = v <;> simp [I, hv]
  rw [← integral_indicator hs, ← integral_indicator_one hs, hIndicator,
    ← hi.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable
      (hI.comp hV).aestronglyMeasurable, ← hIndicator]
  congr 1
  funext ω
  by_cases hv : V ω = v <;> simp [hv]

private theorem integral_cond_preimage_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {ν : Measure Ω} [IsFiniteMeasure ν] {f : Ω → ℝ}
    {V : Ω → α} (hf : Measurable f) (hV : Measurable V) (h : IndepFun f V ν) {v : α}
    (hv : ν (V ⁻¹' {v}) ≠ 0) :
    ∫ ω, f ω ∂(ν[|V ⁻¹' {v}]) = ∫ ω, f ω ∂ν := by
  rw [integral_cond_eq_inv_mul, setIntegral_preimage_eq_mul hf hV h,
    mul_comm (∫ ω, f ω ∂ν), inv_mul_cancel_left₀ ((measureReal_ne_zero_iff).2 hv)]

private theorem setIntegral_eq_integral_cond_mul {ν : Measure Ω} [IsFiniteMeasure ν]
    (s : Set Ω) (f : Ω → ℝ) :
    ∫ ω in s, f ω ∂ν = (∫ ω, f ω ∂(ν[|s])) * ν.real s := by
  by_cases hs : ν s = 0
  · rw [Measure.restrict_eq_zero.2 hs, (measureReal_eq_zero_iff).2 hs, mul_zero,
      integral_zero_measure]
  · rw [integral_cond_eq_inv_mul, mul_comm _ (ν.real s), ← mul_assoc,
      mul_inv_cancel₀ ((measureReal_ne_zero_iff).2 hs), one_mul]

private theorem measurable_select {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] {V : Ω → α} {f : α → Ω → β}
    (hV : Measurable V) (hf : ∀ a, Measurable (f a)) : Measurable (fun ω => f (V ω) ω) := by
  intro t ht
  have hpre : (fun ω => f (V ω) ω) ⁻¹' t = ⋃ a, V ⁻¹' {a} ∩ f a ⁻¹' t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨V ω, rfl, h⟩, fun ⟨a, ha, h⟩ => ha.symm ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun a => (hV (measurableSet_singleton a)).inter (hf a ht)

/-- **The mediation formula.** Let `μ` be a probability measure on `Ω`; let the exposure
`X : Ω → 𝒳`, the covariates `Z : Ω → 𝒵` and the potential mediators `M(x) : Ω → ℳ` be
measurable, with finite mediator and covariate value types. Each of the three value types
has measurable singletons. Let the potential outcomes `Y(x, m) : Ω → ℝ` be measurable and
bounded (`|Y(x, m)| ≤ C`). Assume, for all `x, x', m, z`:
* positivity: `P(X = x, M = m, Z = z) > 0`;
* no exposure–outcome confounding: `Y(x, m)` is independent of `X` given `Z = z`;
* no mediator–outcome confounding: `Y(x, m)` is independent of `M(x)` given `X = x, Z = z`;
* no exposure–mediator confounding: `M(x)` is independent of `X` given `Z = z`;
* no exposure-induced mediator–outcome confounding: `Y(x, m)` is independent of `M(x')` given
  `Z = z`.

Then for all `x₀, x₁`, with `P(z) = μ(Z = z)`, the natural direct effect (NDE) and the
total-minus-direct indirect effect (`NIE = TE - NDE`, holding exposure at `x₁` rather than at
`x₀` as in Pearl 2001's `E[Y(x₀, M(x₁))] - E[Y(x₀, M(x₀))]`) satisfy
`E[Y(x₁, M(x₀))] - E[Y(x₀, M(x₀))] = ∑_{z, m} (E[Y | x₁, m, z] - E[Y | x₀, m, z]) P(m | x₀, z) P(z)`
and
`E[Y(x₁, M(x₁))] - E[Y(x₁, M(x₀))] = ∑_{z, m} E[Y | x₁, m, z] (P(m | x₁, z) - P(m | x₀, z)) P(z)`.

Sources: J. Pearl, "Direct and indirect effects", Proc. 17th Conf. Uncertainty in Artificial
Intelligence (2001) 411–420 (arXiv:1301.2300); T. J. VanderWeele and S. Vansteelandt, "Conceptual
issues concerning mediation, interventions and composition", Stat. Interface 2 (2009) 457–468. -/
theorem mediation_formula [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass ℳ]
    [MeasurableSingletonClass 𝒵] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → 𝒳)
    (Z : Ω → 𝒵) (Mpot : 𝒳 → Ω → ℳ) (Ypot : 𝒳 → ℳ → Ω → ℝ) (hX : Measurable X)
    (hZ : Measurable Z) (hM : ∀ x, Measurable (Mpot x)) (hY : ∀ x m, Measurable (Ypot x m))
    (C : ℝ) (hC : ∀ x m ω, |Ypot x m ω| ≤ C)
    (hpos : ∀ x m z,
      0 < μ.real (X ⁻¹' {x} ∩ observedMediator X Mpot ⁻¹' {m} ∩ Z ⁻¹' {z}))
    (hXY : ∀ x m z, IndepFun (Ypot x m) X (μ[|Z ⁻¹' {z}]))
    (hMY : ∀ x m z, IndepFun (Ypot x m) (Mpot x) (μ[|X ⁻¹' {x} ∩ Z ⁻¹' {z}]))
    (hXM : ∀ x z, IndepFun (Mpot x) X (μ[|Z ⁻¹' {z}]))
    (hcross : ∀ x x' m z, IndepFun (Ypot x m) (Mpot x') (μ[|Z ⁻¹' {z}])) (x₀ x₁ : 𝒳) :
    nestedMean μ Mpot Ypot x₁ x₀ - nestedMean μ Mpot Ypot x₀ x₀ =
        ∑ z, ∑ m, (condMeanOutcome μ X Mpot Ypot Z x₁ m z -
            condMeanOutcome μ X Mpot Ypot Z x₀ m z) *
          condProbMediator μ X Mpot Z m x₀ z * μ.real (Z ⁻¹' {z}) ∧
      nestedMean μ Mpot Ypot x₁ x₁ - nestedMean μ Mpot Ypot x₁ x₀ =
        ∑ z, ∑ m, condMeanOutcome μ X Mpot Ypot Z x₁ m z *
          (condProbMediator μ X Mpot Z m x₁ z - condProbMediator μ X Mpot Z m x₀ z) *
            μ.real (Z ⁻¹' {z}) := by
  let A (x : 𝒳) : Set Ω := X ⁻¹' {x}
  let B (x : 𝒳) (m : ℳ) : Set Ω := Mpot x ⁻¹' {m}
  let S (z : 𝒵) : Set Ω := Z ⁻¹' {z}
  have hA (x : 𝒳) : MeasurableSet (A x) := hX (measurableSet_singleton x)
  have hB (x : 𝒳) (m : ℳ) : MeasurableSet (B x m) := hM x (measurableSet_singleton m)
  have hS (z : 𝒵) : MeasurableSet (S z) := hZ (measurableSet_singleton z)
  -- Inside a fixed exposure cell, the observed mediator is just that exposure's potential
  -- mediator. This avoids requiring global measurability of the exposure-indexed selection.
  have hcell (x : 𝒳) (m : ℳ) (z : 𝒵) :
      A x ∩ observedMediator X Mpot ⁻¹' {m} ∩ S z = (A x ∩ S z) ∩ B x m := by
    ext ω
    simp only [A, B, S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      observedMediator]
    constructor
    · rintro ⟨⟨hx, hm⟩, hz⟩
      exact ⟨⟨hx, hz⟩, hx ▸ hm⟩
    · rintro ⟨⟨hx, hz⟩, hm⟩
      exact ⟨⟨hx, by simpa only [hx] using hm⟩, hz⟩
  have hcell_ne (x : 𝒳) (m : ℳ) (z : 𝒵) : μ ((A x ∩ S z) ∩ B x m) ≠ 0 := by
    rw [← hcell]
    exact (measureReal_ne_zero_iff).1 (hpos x m z).ne'
  have hSA_ne (x : 𝒳) (m : ℳ) (z : 𝒵) : μ (S z ∩ A x) ≠ 0 := by
    rw [Set.inter_comm]
    exact fun h => hcell_ne x m z (measure_mono_null Set.inter_subset_left h)
  -- Consistency in the observed cell, then remove mediator and exposure conditioning in turn.
  have hmean (x : 𝒳) (m : ℳ) (z : 𝒵) :
      condMeanOutcome μ X Mpot Ypot Z x m z = ∫ ω, Ypot x m ω ∂(μ[|S z]) := by
    unfold condMeanOutcome
    change (∫ ω, observedOutcome X Mpot Ypot ω
      ∂(μ[|A x ∩ observedMediator X Mpot ⁻¹' {m} ∩ S z])) = _
    rw [hcell]
    have hobs : observedOutcome X Mpot Ypot =ᵐ[μ[|(A x ∩ S z) ∩ B x m]] Ypot x m := by
      refine ae_cond_of_forall_mem (((hA x).inter (hS z)).inter (hB x m)) ?_
      intro ω hω
      have hx : X ω = x := hω.1.1
      have hm : Mpot x ω = m := hω.2
      simp only [observedOutcome, observedMediator, hx, hm]
    rw [integral_congr_ae hobs, ← cond_cond_eq_cond_inter ((hA x).inter (hS z)) (hB x m),
      integral_cond_preimage_eq (hY x m) (hM x) (hMY x m z)
        (cond_pos_of_inter_ne_zero ((hA x).inter (hS z)) (hcell_ne x m z)).ne',
      Set.inter_comm (A x) (S z), ← cond_cond_eq_cond_inter (hS z) (hA x)]
    exact integral_cond_preimage_eq (hY x m) hX (hXY x m z)
      (cond_pos_of_inter_ne_zero (hS z) (hSA_ne x m z)).ne'
  -- Exposure–mediator independence identifies the other factor, the potential mediator law.
  have hprob (x : 𝒳) (m : ℳ) (z : 𝒵) :
      condProbMediator μ X Mpot Z m x z = (μ[|S z]).real (B x m) := by
    calc
      _ = (μ[|A x ∩ S z]).real (B x m) := by
        change μ.real (observedMediator X Mpot ⁻¹' {m} ∩ A x ∩ S z) /
          μ.real (A x ∩ S z) = _
        rw [Set.inter_comm (observedMediator X Mpot ⁻¹' {m}) (A x), hcell]
        simp only [Measure.real, cond_apply ((hA x).inter (hS z)), ENNReal.toReal_mul,
          ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
      _ = _ := by
        have hmul := (hXM x z).measure_inter_preimage_eq_mul {m} {x}
          (measurableSet_singleton m) (measurableSet_singleton x)
        change (μ[|S z]) (B x m ∩ A x) = (μ[|S z]) (B x m) * (μ[|S z]) (A x) at hmul
        rw [Set.inter_comm (A x) (S z), ← cond_cond_eq_cond_inter (hS z) (hA x),
          Measure.real, cond_apply (hA x), Set.inter_comm (A x) (B x m), hmul,
          mul_comm ((μ[|S z]) (B x m)), ← mul_assoc,
          ENNReal.inv_mul_cancel (cond_pos_of_inter_ne_zero (hS z) (hSA_ne x m z)).ne'
            (measure_ne_top _ _), one_mul]
        rfl
  have hnested (x x' : 𝒳) : nestedMean μ Mpot Ypot x x' =
      ∑ z, ∑ m, condMeanOutcome μ X Mpot Ypot Z x m z *
        condProbMediator μ X Mpot Z m x' z * μ.real (S z) := by
    let f : Ω → ℝ := fun ω => Ypot x (Mpot x' ω) ω
    have hf : Measurable f := measurable_select (hM x') (hY x)
    have hfi (ν : Measure Ω) [IsFiniteMeasure ν] : Integrable f ν :=
      (integrable_const C).mono' hf.aestronglyMeasurable
        (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hC x (Mpot x' ω) ω)
    change (∫ ω, f ω ∂μ) = _
    rw [integral_eq_sum_preimage hZ (hfi μ)]
    refine Finset.sum_congr rfl fun z _ => ?_
    change (∫ ω in S z, f ω ∂μ) = _
    rw [setIntegral_eq_integral_cond_mul, integral_eq_sum_preimage (hM x') (hfi (μ[|S z])),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    change (∫ ω in B x' m, f ω ∂(μ[|S z])) * μ.real (S z) = _
    have heq : Set.EqOn f (Ypot x m) (B x' m) := by
      intro ω hω
      have hm : Mpot x' ω = m := hω
      simp only [f, hm]
    rw [setIntegral_congr_fun (hB x' m) heq,
      setIntegral_preimage_eq_mul (hY x m) (hM x') (hcross x x' m z), hmean, hprob]
  constructor
  · rw [hnested x₁ x₀, hnested x₀ x₀, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  · rw [hnested x₁ x₁, hnested x₁ x₀, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

end MathlibExt.Probability.Causality
