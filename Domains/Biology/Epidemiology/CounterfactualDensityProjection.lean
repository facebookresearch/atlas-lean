/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.DensityProjection
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-!
# The covariate-adjusted density of a counterfactual outcome and its projection onto a model

Observed data `(X, A, Y)` on a probability space `(Ω, P)`: covariates `X : Ω → E`, a treatment
`A : Ω → T` and a real outcome `Y`. For a treatment level `a`, a `ConditionalOutcomeDensity`
packages the propensity score `π_a(x) = P(A = a | X = x)` and the conditional outcome density
`η_a(y | x)` of eqs. (1)–(2) of the source: `π_a` is a version of the conditional probability of
`{A = a}` given `X` (`propensity_spec`) and `η_a(· | x)` is a probability density with
`∫_S η_a(y | x) dy = P(Y ∈ S | X = x, A = a)` (`density_spec`). The covariate-adjusted
marginal density is `p_a(y) = ∫ η_a(y | x) dP(x)` (`adjustedDensity`, eq. (3)).

## Main results

* `map_counterfactual_eq_withDensity`: under positivity (`P(π_a(X) ≥ ε) = 1` for some `ε > 0`),
  consistency (`Y = Y^a` when `A = a`) and exchangeability (`A ⫫ Y^a | X`, Mathlib's
  `CondIndepFun`), the law of the counterfactual outcome `Y^a` has density `p_a`; and
  `integral_comp_counterfactual` gives `E h(Y^a) = ∫ h p_a`.
* `integral_adjustedDensity`: `p_a` is integrable with integral one (no causal assumption).
* `counterfactualProjectionSet` and `counterfactualProjectionParameter`: the projection of `p_a`
  onto a model `{g(·; β) : β ∈ Θ}` by a discrepancy `D_f` over a set `Θ` of admissible parameters,
  eq. (6), for a reference measure `μ` on the outcome space (the general definitions are in
  `MathlibExt.Probability.Statistics.DensityProjection`).
* `projectionMoment_eq_zero_of_mem_counterfactualProjectionSet`: Proposition 1, the moment
  condition `m(β₀) = 0` of eq. (8) for a minimizer of the distance from `p_a`, in the interior
  of `Θ`.
* `truncatedSeries_counterfactual_orthogonality`: Example 1b with the squared `L²(μ)` distance.
* `expFamily_counterfactual_moment_matching`, `expFamily_counterfactual_moment_matching_causal`:
  Example 1a with the Kullback–Leibler divergence over the support `S` of the outcome,
  `∫_S b(y) g(y; β₀) dy = E[E{b(Y) | X, A = a}]`, and, under the causal assumptions, `= E b(Y^a)`.

The general statements about the projection, Corollary 1 for the squared `L²` distance and the
Kullback–Leibler divergence, and Example 1b are in
`MathlibExt.Probability.Statistics.DensityProjection`, which takes any function `p` as target.

Conventions. The conditional density is required to be a probability density for almost
every covariate value (the source determines it only where `π_a(x) > 0`, which positivity makes
almost every `x`). The treatment space `T` is any measurable space with measurable singletons;
only the single level `a` is used. Consistency is assumed almost surely. The propensity is a
measurable version of `P(A = a | X)` with values in `[0, 1]` at every point.
The hypotheses "differentiation under the integral sign is justified" of Proposition 1 and
Example 1a are stated as the explicit domination conditions `MomentRegularity` and
`NormalizationRegularity` of the generic module. The minimization is over an explicit set `Θ` of
parameters (see the generic module for how to choose it) and a minimizer in the interior of `Θ`
(a neighbourhood) is assumed; the
normalization of the exponential family is assumed only near the minimizer, and the reference
measure is Lebesgue measure restricted to a set `S` carrying the outcome (for Lebesgue measure on
all of `ℝ` the member `β = 0` of an exponential family is not a density).

Source: E. H. Kennedy, S. Balakrishnan and L. Wasserman, "Semiparametric counterfactual density
estimation", Biometrika (2023), https://doi.org/10.1093/biomet/asad017, Section 2 (eqs. (1)–(3),
Assumptions 1–3, and the sentence that (3) is the density of `Y^a` under them) and Section 3.1
(Example 1a, eq. (6), Proposition 1). That the density of `Y^a` is (3) under Assumptions 1–3 is
stated in the source without proof; the proof here is derived here.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.CounterfactualDensityProjection

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.DensityProjection
open scoped MeasureTheory

variable {Ω E T : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- The propensity score `π_a(x) = P(A = a | X = x)` and the conditional outcome density
`η_a(y | x)` of eqs. (1) and (2) of the source, for observed data `(X, A, Y)` with law `P` and a
treatment level `a`.

* `propensity` and `density` are measurable (`density` jointly in `(x, y)`), `propensity x ∈ [0, 1]`
  and `density x y ≥ 0` everywhere;
* `propensity_spec`: for every measurable set `C` of covariate values,
  `P(X ∈ C, A = a) = ∫_C π_a d(P ∘ X⁻¹)`, so `π_a` is a version of `P(A = a | X = ·)`;
* `density_spec`: for measurable `C` and `S`,
  `P(X ∈ C, A = a, Y ∈ S) = ∫_C π_a(x) (∫_S η_a(y | x) dy) d(P ∘ X⁻¹)(x)`, which says
  `∫_S η_a(y | x) dy = P(Y ∈ S | X = x, A = a)` wherever `π_a(x) > 0`;
* `ae_integrable`, `ae_integral_eq_one`: `η_a(· | x)` is integrable with integral one for almost
  every `x` under the law of `X`. -/
structure ConditionalOutcomeDensity (P : Measure Ω) (X : Ω → E) (A : Ω → T) (Y : Ω → ℝ)
    (a : T) where
  /-- the propensity score `π_a` -/
  propensity : E → ℝ
  /-- the conditional outcome density `η_a(y | x)`, as a function of `(x, y)` -/
  density : E → ℝ → ℝ
  measurable_propensity : Measurable propensity
  measurable_density : Measurable (Function.uncurry density)
  propensity_mem : ∀ x, propensity x ∈ Set.Icc (0 : ℝ) 1
  density_nonneg : ∀ x y, 0 ≤ density x y
  ae_integrable : ∀ᵐ x ∂P.map X, Integrable (density x)
  ae_integral_eq_one : ∀ᵐ x ∂P.map X, ∫ y, density x y = 1
  propensity_spec : ∀ C, MeasurableSet C →
    P.real {ω | X ω ∈ C ∧ A ω = a} = ∫ x in C, propensity x ∂P.map X
  density_spec : ∀ C S, MeasurableSet C → MeasurableSet S →
    P.real {ω | X ω ∈ C ∧ A ω = a ∧ Y ω ∈ S} =
      ∫ x in C, propensity x * (∫ y in S, density x y) ∂P.map X

/-- The covariate-adjusted marginal density `p_a(y) = ∫ η_a(y | x) dP(x)` of eq. (3) of the
source: the conditional outcome density averaged over the law `P ∘ X⁻¹` of the covariates. -/
noncomputable def adjustedDensity {P : Measure Ω} {X : Ω → E} {A : Ω → T} {Y : Ω → ℝ} {a : T}
    (d : ConditionalOutcomeDensity P X A Y a) (y : ℝ) : ℝ :=
  ∫ x, d.density x y ∂P.map X

namespace ConditionalOutcomeDensity

variable {P : Measure Ω} {X : Ω → E} {A : Ω → T} {Y : Ω → ℝ} {a : T}
  (d : ConditionalOutcomeDensity P X A Y a)

/-- `x ↦ ∫_S η_a(y | x) dy` is measurable. -/
theorem measurable_setIntegral_density {S : Set ℝ} :
    Measurable fun x => ∫ y in S, d.density x y :=
  ((d.measurable_density.stronglyMeasurable).integral_prod_right'
    (ν := volume.restrict S)).measurable

/-- For measurable `S`, `∫_S η_a(y | x) dy ∈ [0, 1]` for almost every `x`. -/
theorem setIntegral_density_mem {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ᵐ x ∂P.map X, ∫ y in S, d.density x y ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [d.ae_integrable, d.ae_integral_eq_one] with x h1 h2
  refine ⟨setIntegral_nonneg hS fun y _ => d.density_nonneg x y, ?_⟩
  rw [← h2]
  exact setIntegral_le_integral h1 (Filter.Eventually.of_forall (d.density_nonneg x))

/-- On a probability space of covariates, `(x, y) ↦ η_a(y | x)` is integrable on the product of
the covariate law and Lebesgue measure restricted to any measurable `S`. -/
theorem integrable_density_prod [IsProbabilityMeasure P] {S : Set ℝ}
    (hS : MeasurableSet S) :
    Integrable (Function.uncurry d.density) ((P.map X).prod (volume.restrict S)) := by
  rw [integrable_prod_iff d.measurable_density.aestronglyMeasurable]
  constructor
  · filter_upwards [d.ae_integrable] with x hx using hx.restrict
  · refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · exact (d.measurable_density.norm.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict S)).aestronglyMeasurable
    · filter_upwards [d.setIntegral_density_mem hS] with x hx
      have : ∫ y, ‖Function.uncurry d.density (x, y)‖ ∂(volume.restrict S) =
          ∫ y in S, d.density x y := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp [d.density_nonneg]
      rw [this, Real.norm_of_nonneg hx.1]
      simpa using hx.2

end ConditionalOutcomeDensity

section lemmas

variable [MeasurableSpace T] {P : Measure Ω} {X : Ω → E} {A : Ω → T} {Y : Ω → ℝ} {a : T}

/-- Characterization of a version of a conditional expectation given `X` by its integrals over
the sets `X⁻¹ C`: if `G` is measurable and integrable for the law of `X`, and
`∫_{X ∈ C} f dP = ∫_C G d(P ∘ X⁻¹)` for every measurable `C`, then `G ∘ X` is a version of
`P[f | σ(X)]`. -/
private theorem ae_eq_condExp_comap [IsProbabilityMeasure P] {f : Ω → ℝ} {G : E → ℝ}
    (hX : Measurable X)
    (hf : Integrable f P) (hG : Measurable G) (hGint : Integrable G (P.map X))
    (h : ∀ C, MeasurableSet C → ∫ ω in X ⁻¹' C, f ω ∂P = ∫ x in C, G x ∂(P.map X)) :
    (fun ω => G (X ω)) =ᵐ[P] P[f | MeasurableSpace.comap X inferInstance] := by
  have hGX : Integrable (fun ω => G (X ω)) P :=
    (integrable_map_measure hG.aestronglyMeasurable hX.aemeasurable).1 hGint
  refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hf ?_ ?_ ?_
  · intro s _ _
    exact hGX.integrableOn
  · intro s hs _
    obtain ⟨C, hC, rfl⟩ := hs
    rw [h C hC, setIntegral_map hC hG.aestronglyMeasurable hX.aemeasurable]
  · exact (hG.comp (comap_measurable X)).aestronglyMeasurable

omit [MeasurableSpace E] in
/-- The integral of an indicator of a measurable set over `X⁻¹ C` is the real measure of the
intersection. -/
private theorem integral_indicator_preimage {C : Set E}
    {B : Set Ω} (hB : MeasurableSet B) :
    ∫ ω in X ⁻¹' C, B.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real {ω | X ω ∈ C ∧ ω ∈ B} := by
  rw [setIntegral_indicator hB]
  simp only [integral_const, smul_eq_mul, mul_one]
  rw [measureReal_restrict_apply_univ]
  congr 1

/-- The propensity `π_a ∘ X` is a version of `P(A = a | X)`. -/
theorem ae_eq_condExp_propensity [IsProbabilityMeasure P]
    (d : ConditionalOutcomeDensity P X A Y a)
    (hX : Measurable X) (hA : Measurable A) [MeasurableSingletonClass T] :
    (fun ω => d.propensity (X ω)) =ᵐ[P]
      P⟦A ⁻¹' {a} | MeasurableSpace.comap X inferInstance⟧ := by
  have hAm : MeasurableSet (A ⁻¹' {a}) := hA (measurableSet_singleton a)
  refine ae_eq_condExp_comap hX ((integrable_const (1 : ℝ)).indicator hAm)
    d.measurable_propensity ?_ ?_
  · refine Integrable.mono' (integrable_const (1 : ℝ))
      d.measurable_propensity.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (d.propensity_mem x).1]; exact (d.propensity_mem x).2
  · intro C hC
    rw [integral_indicator_preimage (X := X) (C := C) hAm, ← d.propensity_spec C hC]
    rfl

/-- `π_a(X) ∫_S η_a(y | X) dy` is a version of `P(A = a, Y ∈ S | X)`. -/
theorem ae_eq_condExp_outcome [IsProbabilityMeasure P]
    (d : ConditionalOutcomeDensity P X A Y a)
    (hX : Measurable X) (hA : Measurable A) (hY : Measurable Y) [MeasurableSingletonClass T]
    {S : Set ℝ} (hS : MeasurableSet S) :
    (fun ω => d.propensity (X ω) * ∫ y in S, d.density (X ω) y) =ᵐ[P]
      P⟦A ⁻¹' {a} ∩ Y ⁻¹' S | MeasurableSpace.comap X inferInstance⟧ := by
  have hB : MeasurableSet (A ⁻¹' {a} ∩ Y ⁻¹' S) :=
    (hA (measurableSet_singleton a)).inter (hY hS)
  have hm : Measurable fun x => d.propensity x * ∫ y in S, d.density x y :=
    d.measurable_propensity.mul d.measurable_setIntegral_density
  refine ae_eq_condExp_comap (G := fun x => d.propensity x * ∫ y in S, d.density x y) hX
    ((integrable_const (1 : ℝ)).indicator hB) hm ?_ ?_
  · refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable ?_
    filter_upwards [d.setIntegral_density_mem hS] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (d.propensity_mem x).1, abs_of_nonneg hx.1]
    calc d.propensity x * ∫ y in S, d.density x y ≤ 1 * 1 :=
          mul_le_mul (d.propensity_mem x).2 hx.2 hx.1 zero_le_one
      _ = 1 := one_mul 1
  · intro C hC
    rw [integral_indicator_preimage (X := X) (C := C) hB, ← d.density_spec C S hC hS]
    congr 1

end lemmas

section adjusted

variable {P : Measure Ω} {X : Ω → E} {A : Ω → T} {Y : Ω → ℝ} {a : T}

/-- The adjusted density is nonnegative. -/
theorem adjustedDensity_nonneg (d : ConditionalOutcomeDensity P X A Y a) (y : ℝ) :
    0 ≤ adjustedDensity d y :=
  integral_nonneg fun x => d.density_nonneg x y

/-- The adjusted density `p_a` is measurable. -/
theorem measurable_adjustedDensity [IsProbabilityMeasure P]
    (d : ConditionalOutcomeDensity P X A Y a) :
    Measurable (adjustedDensity d) :=
  (d.measurable_density.stronglyMeasurable.integral_prod_left' (μ := P.map X)).measurable

/-- The adjusted density `p_a` is integrable. -/
theorem integrable_adjustedDensity [IsProbabilityMeasure P]
    (d : ConditionalOutcomeDensity P X A Y a) :
    Integrable (adjustedDensity d) := by
  have h := d.integrable_density_prod (S := Set.univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  exact h.integral_prod_right

/-- The adjusted density `p_a` integrates to one. This uses no causal assumption. -/
theorem integral_adjustedDensity [IsProbabilityMeasure P]
    (d : ConditionalOutcomeDensity P X A Y a) :
    ∫ y, adjustedDensity d y = 1 := by
  have h := d.integrable_density_prod (S := Set.univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  have hswap := integral_integral_swap (f := d.density) h
  unfold adjustedDensity
  rw [← hswap]
  have : ∀ᵐ x ∂P.map X, ∫ y, d.density x y = 1 := d.ae_integral_eq_one
  rw [integral_congr_ae this]
  simp

/-- Fubini for the adjusted density: for `h` with `(x, y) ↦ h(y) η_a(y | x)` integrable on the
product of the covariate law and Lebesgue measure,
`∫ h p_a = ∫ (∫ h(y) η_a(y | x) dy) d(P ∘ X⁻¹)(x)`, that is `E[E{h(Y) | X, A = a}]` with
`E{h(Y) | X = x, A = a} = ∫ h(y) η_a(y | x) dy`. -/
theorem integral_mul_adjustedDensity [IsProbabilityMeasure P]
    (d : ConditionalOutcomeDensity P X A Y a) (h : ℝ → ℝ)
    (hint : Integrable (fun z : E × ℝ => h z.2 * d.density z.1 z.2) ((P.map X).prod volume)) :
    ∫ y, h y * adjustedDensity d y = ∫ x, (∫ y, h y * d.density x y) ∂(P.map X) := by
  have hswap := integral_integral_swap (f := fun x y => h y * d.density x y) hint
  unfold adjustedDensity
  rw [hswap]
  congr 1; ext y
  rw [integral_const_mul]

/-- If `(x, y) ↦ h(y) η_a(y | x)` is integrable on the product, `h * p_a` is integrable. -/
theorem integrable_mul_adjustedDensity [IsProbabilityMeasure P]
    (d : ConditionalOutcomeDensity P X A Y a) (h : ℝ → ℝ)
    (hint : Integrable (fun z : E × ℝ => h z.2 * d.density z.1 z.2) ((P.map X).prod volume)) :
    Integrable fun y => h y * adjustedDensity d y := by
  have := hint.integral_prod_right
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [adjustedDensity]
  rw [integral_const_mul]

end adjusted

section identification

variable [MeasurableSpace T] {P : Measure Ω} {X : Ω → E} {A : Ω → T} {Y : Ω → ℝ} {a : T}

/-- The key step of identification: under positivity, consistency and exchangeability, the
counterfactual outcome `Y^a` satisfies `P(Y^a ∈ S) = ∫_S p_a` for measurable `S`. -/
theorem measure_counterfactual_preimage [StandardBorelSpace Ω] [IsProbabilityMeasure P]
    [MeasurableSingletonClass T] (d : ConditionalOutcomeDensity P X A Y a) (Yα : Ω → ℝ)
    (hX : Measurable X) (hA : Measurable A) (hY : Measurable Y) (hYα : Measurable Yα)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ᵐ ω ∂P, ε ≤ d.propensity (X ω))
    (hcons : ∀ᵐ ω ∂P, A ω = a → Y ω = Yα ω)
    (hexch : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le A Yα P)
    {S : Set ℝ} (hS : MeasurableSet S) :
    P.real (Yα ⁻¹' S) = ∫ y in S, adjustedDensity d y := by
  have hUm : MeasurableSet (Yα ⁻¹' S) := hYα hS
  set q : E → ℝ := fun x => ∫ y in S, d.density x y with hq
  have h1 := ae_eq_condExp_propensity d hX hA
  have h2 := ae_eq_condExp_outcome d hX hA hY hS
  have h3 : P⟦A ⁻¹' {a} ∩ Yα ⁻¹' S | MeasurableSpace.comap X inferInstance⟧
      =ᵐ[P] P⟦A ⁻¹' {a} | MeasurableSpace.comap X inferInstance⟧ *
        P⟦Yα ⁻¹' S | MeasurableSpace.comap X inferInstance⟧ :=
    (condIndepFun_iff _ _ _ _ hA hYα P).1 hexch _ _ ⟨{a}, measurableSet_singleton a, rfl⟩
      ⟨S, hS, rfl⟩
  have h4 : P⟦A ⁻¹' {a} ∩ Yα ⁻¹' S | MeasurableSpace.comap X inferInstance⟧
      =ᵐ[P] P⟦A ⁻¹' {a} ∩ Y ⁻¹' S | MeasurableSpace.comap X inferInstance⟧ := by
    refine condExp_congr_ae ?_
    filter_upwards [hcons] with ω hω
    by_cases hA' : A ω = a
    · have := hω hA'
      have hiff : (ω ∈ A ⁻¹' {a} ∩ Yα ⁻¹' S) ↔ (ω ∈ A ⁻¹' {a} ∩ Y ⁻¹' S) := by
        simp only [Set.mem_inter_iff, Set.mem_preimage, this]
      by_cases hm : ω ∈ A ⁻¹' {a} ∩ Y ⁻¹' S
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.2 hm)]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun h => hm (hiff.1 h))]
    · simp [Set.indicator, Set.mem_inter_iff, Set.mem_preimage, hA']
  have h5 : P⟦Yα ⁻¹' S | MeasurableSpace.comap X inferInstance⟧ =ᵐ[P] fun ω => q (X ω) := by
    filter_upwards [h1, h2, h3, h4, hpos] with ω e1 e2 e3 e4 e5
    have hπ : 0 < d.propensity (X ω) := lt_of_lt_of_le hε e5
    simp only [Pi.mul_apply] at e3
    have : d.propensity (X ω) * q (X ω) =
        d.propensity (X ω) *
          (P⟦Yα ⁻¹' S | MeasurableSpace.comap X inferInstance⟧) ω := by
      rw [e2, ← e4, e3, ← e1]
    exact (mul_left_cancel₀ hπ.ne' this).symm
  have hqmeas : Measurable q := d.measurable_setIntegral_density
  have hint := d.integrable_density_prod (S := S) hS
  calc P.real (Yα ⁻¹' S) = ∫ ω, (Yα ⁻¹' S).indicator (fun _ => (1 : ℝ)) ω ∂P := by
        rw [integral_indicator hUm]; simp
    _ = ∫ ω, (P⟦Yα ⁻¹' S | MeasurableSpace.comap X inferInstance⟧) ω ∂P :=
        (integral_condExp hX.comap_le).symm
    _ = ∫ ω, q (X ω) ∂P := integral_congr_ae h5
    _ = ∫ x, q x ∂(P.map X) :=
        (integral_map hX.aemeasurable hqmeas.aestronglyMeasurable).symm
    _ = ∫ x, ∫ y, d.density x y ∂(volume.restrict S) ∂(P.map X) := rfl
    _ = ∫ y, ∫ x, d.density x y ∂(P.map X) ∂(volume.restrict S) :=
        integral_integral_swap (f := d.density) hint
    _ = ∫ y in S, adjustedDensity d y := rfl

/-- **Identification** (the statement after eq. (3) of the source): under positivity
`P(π_a(X) ≥ ε) = 1` for some `ε > 0` (Assumption 1), consistency, `Y = Y^a` when `A = a`
(Assumption 2), and exchangeability, `A ⫫ Y^a | X`, in Mathlib's `CondIndepFun` for the
σ-algebra generated by `X` (Assumption 3), the covariate-adjusted density `p_a` of eq. (3) is the
density of the counterfactual outcome `Y^a`: the law of `Y^a` is Lebesgue measure with density
`p_a`. The probability space is standard Borel (so that conditional independence is defined),
and consistency is assumed almost surely. -/
theorem map_counterfactual_eq_withDensity [StandardBorelSpace Ω] [IsProbabilityMeasure P]
    [MeasurableSingletonClass T] (d : ConditionalOutcomeDensity P X A Y a) (Yα : Ω → ℝ)
    (hX : Measurable X) (hA : Measurable A) (hY : Measurable Y) (hYα : Measurable Yα)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ᵐ ω ∂P, ε ≤ d.propensity (X ω))
    (hcons : ∀ᵐ ω ∂P, A ω = a → Y ω = Yα ω)
    (hexch : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le A Yα P) :
    P.map Yα = volume.withDensity fun y => ENNReal.ofReal (adjustedDensity d y) := by
  have hint := integrable_adjustedDensity d
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hYα hS, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Filter.Eventually.of_forall (adjustedDensity_nonneg d)),
    ← measure_counterfactual_preimage d Yα hX hA hY hYα hε hpos hcons hexch hS]
  simp [Measure.real]

/-- Under the assumptions of `map_counterfactual_eq_withDensity`, the expectation of a function
of the counterfactual outcome is `E h(Y^a) = ∫ h(y) p_a(y) dy`. -/
theorem integral_comp_counterfactual [StandardBorelSpace Ω] [IsProbabilityMeasure P]
    [MeasurableSingletonClass T] (d : ConditionalOutcomeDensity P X A Y a) (Yα : Ω → ℝ)
    (hX : Measurable X) (hA : Measurable A) (hY : Measurable Y) (hYα : Measurable Yα)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ᵐ ω ∂P, ε ≤ d.propensity (X ω))
    (hcons : ∀ᵐ ω ∂P, A ω = a → Y ω = Yα ω)
    (hexch : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le A Yα P)
    {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ ω, h (Yα ω) ∂P = ∫ y, h y * adjustedDensity d y := by
  have hmap := map_counterfactual_eq_withDensity d Yα hX hA hY hYα hε hpos hcons hexch
  rw [← integral_map hYα.aemeasurable hh.aestronglyMeasurable, hmap,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun y => ENNReal.ofReal (adjustedDensity d y))
      ((measurable_adjustedDensity d).ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp [ENNReal.toReal_ofReal (adjustedDensity_nonneg d y), mul_comm]

end identification

section projection

variable {P : Measure Ω} {X : Ω → E} {A : Ω → T} {Y : Ω → ℝ} {a : T}

/-- The set of projection parameters `β₀ = arg min_β D_f(p_a, g(·; β))` of eq. (6) of the source:
all minimizers over a set `Θ` of parameters of `β ↦ D_f(p_a, g(·; β))`, with
`D_f(p, q) = ∫ f(p, q) q dμ` of eq. (7), `μ` the reference measure on the outcome space and
`p_a = adjustedDensity d` the covariate-adjusted density. It is the projection set of
`MathlibExt.Probability.Statistics.DensityProjection.projectionSet` for the target `p_a`; it
may be empty or have several points. See the module documentation of the generic module for why
`Θ` is explicit and how to choose it (a subset of `admissibleParameters`, and of
`densityParameters` for a family of densities). -/
noncomputable def counterfactualProjectionSet {k : ℕ} (d : ConditionalOutcomeDensity P X A Y a)
    (μ : Measure ℝ) (Θ : Set (Fin k → ℝ)) (f : ℝ → ℝ → ℝ) (g : (Fin k → ℝ) → ℝ → ℝ) :
    Set (Fin k → ℝ) :=
  projectionSet μ Θ f (adjustedDensity d) g

/-- The projection parameter `β₀` of eq. (6): the minimizer of `β ↦ D_f(p_a, g(·; β))` over `Θ`
when it is unique, and `0` otherwise (see `projectionParameter`). -/
noncomputable def counterfactualProjectionParameter {k : ℕ}
    (d : ConditionalOutcomeDensity P X A Y a) (μ : Measure ℝ) (Θ : Set (Fin k → ℝ))
    (f : ℝ → ℝ → ℝ) (g : (Fin k → ℝ) → ℝ → ℝ) : Fin k → ℝ :=
  projectionParameter μ Θ f (adjustedDensity d) g

/-- When the minimizer is unique, the projection parameter of `p_a` is a minimizer. -/
theorem counterfactualProjectionParameter_mem {k : ℕ} (d : ConditionalOutcomeDensity P X A Y a)
    {μ : Measure ℝ} {Θ : Set (Fin k → ℝ)} {f : ℝ → ℝ → ℝ} {g : (Fin k → ℝ) → ℝ → ℝ}
    (h : ∃! β, β ∈ counterfactualProjectionSet d μ Θ f g) :
    counterfactualProjectionParameter d μ Θ f g ∈ counterfactualProjectionSet d μ Θ f g :=
  projectionParameter_mem h

/-- **Proposition 1** of the source for the counterfactual density: if `g` is differentiable in
`β`, `f` is differentiable in its second argument with derivative `f₂'` (`hg`, `hf`, near `β₀`),
differentiation under the integral sign is justified (`MomentRegularity`) and `β₀` minimizes
`D_f(p_a, g(·; β))` over `Θ` and lies in the interior of `Θ`, then `β₀` solves the moment
condition `m(β₀) = 0` of eq. (8):
`∫ ∂g(y; β₀)/∂β_j * {f(p_a(y), g(y; β₀)) + g(y; β₀) f₂'(p_a(y), g(y; β₀))} dμ = 0`.
Uniqueness of the minimizer is not needed for this direction. -/
theorem projectionMoment_eq_zero_of_mem_counterfactualProjectionSet {k : ℕ}
    (d : ConditionalOutcomeDensity P X A Y a) {μ : Measure ℝ} {Θ : Set (Fin k → ℝ)}
    {f f₂' : ℝ → ℝ → ℝ} {g : (Fin k → ℝ) → ℝ → ℝ} {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ}
    (hΘ : Θ ∈ nhds β₀) (hs : s ∈ nhds β₀)
    (hg : ∀ᵐ y ∂μ, ∀ β ∈ s, DifferentiableAt ℝ (fun β' => g β' y) β)
    (hf : ∀ᵐ y ∂μ, ∀ β ∈ s,
      HasDerivAt (f (adjustedDensity d y)) (f₂' (adjustedDensity d y) (g β y)) (g β y))
    (h : MomentRegularity μ f f₂' (adjustedDensity d) g s β₀)
    (hβ₀ : β₀ ∈ counterfactualProjectionSet d μ Θ f g) (j : Fin k) :
    projectionMoment μ f f₂' (adjustedDensity d) g β₀ j = 0 :=
  projectionMoment_eq_zero hΘ hs hg hf h hβ₀ j

/-- **Example 1b** for the counterfactual density: let `β₀` minimize the distance of
`squaredL2Discrepancy` from `p_a` (it is the squared `L²(μ)` distance `‖p_a - g(·; β)‖²` when
`Θ ⊆ admissibleParameters`) over `Θ`, in the interior of `Θ`, for the truncated series
`g(y; β) = q(y) + ∑ⱼ βⱼ bⱼ(y)`, with differentiation under the integral sign justified
(`MomentRegularity`) and `g(y; β) ≠ 0` for `μ`-almost every `y`, for `β` in a neighbourhood `s` of
`β₀`. Then `∫ bⱼ(y) {q(y) + β₀ᵀ b(y) - p_a(y)} dμ = 0` for every `j`. -/
theorem truncatedSeries_counterfactual_orthogonality {k : ℕ}
    (d : ConditionalOutcomeDensity P X A Y a) (μ : Measure ℝ) (Θ : Set (Fin k → ℝ))
    (q : ℝ → ℝ) (b : Fin k → ℝ → ℝ) {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ}
    (hΘ : Θ ∈ nhds β₀) (hs : s ∈ nhds β₀)
    (hne : ∀ᵐ y ∂μ, ∀ β ∈ s, truncatedSeries q b β y ≠ 0)
    (hreg : MomentRegularity μ squaredL2Discrepancy squaredL2Deriv (adjustedDensity d)
      (truncatedSeries q b) s β₀)
    (hβ₀ : β₀ ∈ counterfactualProjectionSet d μ Θ squaredL2Discrepancy (truncatedSeries q b))
    (j : Fin k) :
    ∫ y, b j y * (truncatedSeries q b β₀ y - adjustedDensity d y) ∂μ = 0 :=
  truncatedSeries_orthogonality μ Θ q (adjustedDensity d) b hΘ hs hne hreg hβ₀ j

/-- If the conditional outcome density vanishes off a set `S` (the support of the outcome), so
does the adjusted density. -/
theorem adjustedDensity_eq_zero_of_notMem (d : ConditionalOutcomeDensity P X A Y a) {S : Set ℝ}
    (hsupp : ∀ x y, y ∉ S → d.density x y = 0) {y : ℝ} (hy : y ∉ S) :
    adjustedDensity d y = 0 := by
  simp [adjustedDensity, hsupp _ _ hy]

/-- **Example 1a** (moment matching), for the counterfactual density. Let `S` be a set of
positive Lebesgue measure outside of which the conditional outcome density vanishes (the support
of the outcome, such as `[0, 1]`), and `μ` Lebesgue measure restricted to `S`. Suppose `β₀`
minimizes the distance of `klDiscrepancy` from `p_a` over a set `Θ` of parameters, in the interior
of `Θ` (it is the Kullback–Leibler divergence `KL(p_a, g(·; β))` when
`Θ ⊆ admissibleParameters ∩ densityParameters` of the family), for the exponential family
`g(y; β) = exp{βᵀ b(y) - C(β)}`, `C(β) = log ∫_S exp{βᵀ b(y)} dy`. Assume that on a neighbourhood
`s` of `β₀`: `C` is differentiable and `y ↦ exp{βᵀ b(y)}` is integrable on `S`; that
differentiation under the integral sign is justified for the discrepancy (`MomentRegularity`) and
for the normalization (`NormalizationRegularity`); and that each `(x, y) ↦ b_j(y) η_a(y | x)` is
integrable for the product of the covariate law and Lebesgue measure. Then
`∫_S b_j(y) g(y; β₀) dy = ∫ (∫ b_j(y) η_a(y | x) dy) d(P ∘ X⁻¹)(x)`: the expectation of `b_j`
under `g(·; β₀)` equals `E[E{b_j(Y) | X, A = a}]`. -/
theorem expFamily_counterfactual_moment_matching [IsProbabilityMeasure P] {k : ℕ}
    (d : ConditionalOutcomeDensity P X A Y a) {S : Set ℝ}
    (hS0 : volume S ≠ 0) (hsupp : ∀ x y, y ∉ S → d.density x y = 0)
    (Θ : Set (Fin k → ℝ)) (b : Fin k → ℝ → ℝ)
    {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ} (hΘ : Θ ∈ nhds β₀) (hs : s ∈ nhds β₀)
    (hC : ∀ β ∈ s, DifferentiableAt ℝ (expFamilyLogPartition (volume.restrict S) b) β)
    (hZ : ∀ β ∈ s, IntegrableOn (fun y => Real.exp (∑ j, β j * b j y)) S)
    (hnorm : NormalizationRegularity (volume.restrict S) (expFamily (volume.restrict S) b) s β₀)
    (hreg : MomentRegularity (volume.restrict S) klDiscrepancy klDeriv (adjustedDensity d)
      (expFamily (volume.restrict S) b) s β₀)
    (hβ₀ : β₀ ∈ counterfactualProjectionSet d (volume.restrict S) Θ klDiscrepancy
      (expFamily (volume.restrict S) b))
    (hbη : ∀ j, Integrable (fun z : E × ℝ => b j z.2 * d.density z.1 z.2)
      ((P.map X).prod volume)) (j : Fin k) :
    ∫ y in S, b j y * expFamily (volume.restrict S) b β₀ y =
      ∫ x, (∫ y, b j y * d.density x y) ∂(P.map X) := by
  have : NeZero (volume.restrict S) := ⟨by simpa [Measure.restrict_eq_zero] using hS0⟩
  have hzero : ∀ y, y ∉ S → adjustedDensity d y = 0 := fun y hy =>
    adjustedDensity_eq_zero_of_notMem d hsupp hy
  have hcongr : ∀ h : ℝ → ℝ, ∫ y in S, h y * adjustedDensity d y = ∫ y, h y * adjustedDensity d y :=
    fun h => setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      simp [hzero y hy]
  rw [← integral_mul_adjustedDensity d (b j) (hbη j), ← hcongr (b j)]
  refine expFamily_moment_matching (volume.restrict S) Θ b (adjustedDensity d) hΘ hs hC hZ hnorm
    hreg hβ₀ (integrable_adjustedDensity d).integrableOn ?_
    (fun j => (integrable_mul_adjustedDensity d (b j) (hbη j)).integrableOn) j
  have := integral_adjustedDensity d
  rwa [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun y hy => hzero y hy)]
    at this

/-- **Example 1a** under the causal assumptions: in `expFamily_counterfactual_moment_matching`,
with positivity, consistency and exchangeability (`map_counterfactual_eq_withDensity`), the
projection parameter matches the moments of the counterfactual outcome,
`∫_S b_j(y) g(y; β₀) dy = E b_j(Y^a)`. -/
theorem expFamily_counterfactual_moment_matching_causal [StandardBorelSpace Ω]
    [IsProbabilityMeasure P] [MeasurableSpace T] [MeasurableSingletonClass T] {k : ℕ}
    (d : ConditionalOutcomeDensity P X A Y a) (Yα : Ω → ℝ)
    (hX : Measurable X) (hA : Measurable A) (hY : Measurable Y) (hYα : Measurable Yα)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ᵐ ω ∂P, ε ≤ d.propensity (X ω))
    (hcons : ∀ᵐ ω ∂P, A ω = a → Y ω = Yα ω)
    (hexch : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le A Yα P)
    {S : Set ℝ} (hS0 : volume S ≠ 0)
    (hsupp : ∀ x y, y ∉ S → d.density x y = 0)
    (Θ : Set (Fin k → ℝ)) (b : Fin k → ℝ → ℝ) (hb : ∀ j, Measurable (b j))
    {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ} (hΘ : Θ ∈ nhds β₀) (hs : s ∈ nhds β₀)
    (hC : ∀ β ∈ s, DifferentiableAt ℝ (expFamilyLogPartition (volume.restrict S) b) β)
    (hZ : ∀ β ∈ s, IntegrableOn (fun y => Real.exp (∑ j, β j * b j y)) S)
    (hnorm : NormalizationRegularity (volume.restrict S) (expFamily (volume.restrict S) b) s β₀)
    (hreg : MomentRegularity (volume.restrict S) klDiscrepancy klDeriv (adjustedDensity d)
      (expFamily (volume.restrict S) b) s β₀)
    (hβ₀ : β₀ ∈ counterfactualProjectionSet d (volume.restrict S) Θ klDiscrepancy
      (expFamily (volume.restrict S) b))
    (hbη : ∀ j, Integrable (fun z : E × ℝ => b j z.2 * d.density z.1 z.2)
      ((P.map X).prod volume)) (j : Fin k) :
    ∫ y in S, b j y * expFamily (volume.restrict S) b β₀ y = ∫ ω, b j (Yα ω) ∂P := by
  rw [integral_comp_counterfactual d Yα hX hA hY hYα hε hpos hcons hexch (hb j)]
  exact (expFamily_counterfactual_moment_matching d hS0 hsupp Θ b hΘ hs hC hZ hnorm hreg hβ₀
    hbη j).trans (integral_mul_adjustedDensity d (b j) (hbη j)).symm

end projection

end Domains.Biology.Epidemiology.CounterfactualDensityProjection
