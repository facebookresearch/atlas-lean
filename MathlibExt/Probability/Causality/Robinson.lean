/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.CausalIdentification
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Independence.Conditional
import MathlibExt.MeasureTheory.Function.ConditionalExpectation.BestPredictor
import MathlibExt.Probability.Causality.MissingData.MARBridge

/-!
# Robinson decomposition and the population R-loss

The covariate information is a sub-σ-algebra `m` (in particular `σ(X)`). The observed treatment
is the indicator of a measurable event `T`, and `observed T Y₀ Y₁` enforces consistency. The
CATE is `E[Y₁ - Y₀ | m]`, represented on the original probability space; for functions of `X`,
almost-sure equality on this space is equality up to null sets of the law of `X`.

The population loss uses the true nuisance functions. It is not the finite-sample R-learner
objective (Nie and Wager, eq. 4), which replaces the two conditional means by held-out fold
predictions, averages the squared residuals over the sample, and adds a complexity penalty.

## References

* X. Nie and S. Wager, *Quasi-oracle estimation of heterogeneous treatment effects*,
  Biometrika **108** (2021), 299–319. <https://doi.org/10.1093/biomet/asaa076>
* P. M. Robinson, *Root-N-consistent semiparametric regression*, Econometrica **56** (1988),
  931–954. <https://doi.org/10.2307/1912705>
-/

@[expose] public section

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

namespace MathlibExt.Probability.Causality

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The population **R-loss** at a candidate `τ`: the expected squared residual after subtracting
`(1_T - E[1_T | m]) τ` from `Y - E[Y | m]`. The Bochner integral is totalized outside the
integrable case; the population characterization uses square-integrable residuals. -/
noncomputable def rLoss (μ : Measure Ω) (m : MeasurableSpace Ω) (T : Set Ω)
    (Y τ : Ω → ℝ) : ℝ :=
  ∫ ω, (Y ω - μ[Y | m] ω - (T.indicator 1 ω - μ[T.indicator 1 | m] ω) * τ ω) ^ 2 ∂μ

private lemma indicator_mul (T : Set Ω) (f : Ω → ℝ) :
    T.indicator f = T.indicator (1 : Ω → ℝ) * f := by
  funext ω
  by_cases h : ω ∈ T <;> simp [h]

private lemma condExp_indicator_factor [IsFiniteMeasure μ] [StandardBorelSpace Ω]
    (hm : m ≤ mΩ) {T : Set Ω} (hT : MeasurableSet T) {f : Ω → ℝ} (hf : Measurable f)
    (hfi : Integrable f μ)
    (hind : CondIndepFun m hm (T.indicator (1 : Ω → ℝ)) f μ) :
    μ[T.indicator f | m] =ᵐ[μ] μ[T.indicator 1 | m] * μ[f | m] := by
  have hW : Measurable (T.indicator (1 : Ω → ℝ)) := measurable_const.indicator hT
  have hWi : Integrable (T.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hT
  have hprod : Integrable (T.indicator (1 : Ω → ℝ) * f) μ := by
    rw [← indicator_mul]
    exact hfi.indicator hT
  rw [indicator_mul T f]
  exact MissingData.condExp_mul_of_condIndepFun hm hW hf hind hWi hfi hprod

private lemma measurableSet_join_cases {T s : Set Ω}
    (hs : MeasurableSet[m ⊔ generateFrom {T}] s) :
    ∃ a b : Set Ω, MeasurableSet[m] a ∧ MeasurableSet[m] b ∧
      s = (T ∩ a) ∪ (Tᶜ ∩ b) := by
  have hgen : GenerateMeasurable
      {u : Set Ω | MeasurableSet[m] u ∨ MeasurableSet[generateFrom {T}] u} s :=
    measurableSet_sup.mp hs
  clear hs
  induction hgen with
  | basic u hu =>
    rcases hu with hu | hu
    · exact ⟨u, u, hu, hu, by ext ω; by_cases h : ω ∈ T <;> simp [h]⟩
    · rcases measurableSet_generateFrom_singleton_iff.mp hu with rfl | rfl | rfl | rfl
      · exact ⟨∅, ∅, .empty, .empty, by simp⟩
      · exact ⟨Set.univ, ∅, .univ, .empty, by simp⟩
      · exact ⟨∅, Set.univ, .empty, .univ, by simp⟩
      · exact ⟨Set.univ, Set.univ, .univ, .univ, by simp⟩
  | empty => exact ⟨∅, ∅, .empty, .empty, by simp⟩
  | compl u _ ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := ih
    exact ⟨aᶜ, bᶜ, ha.compl, hb.compl, by ext ω; by_cases h : ω ∈ T <;> simp [h]⟩
  | iUnion u _ ih =>
    choose a b ha hb hu using ih
    refine ⟨⋃ i, a i, ⋃ i, b i, .iUnion ha, .iUnion hb, ?_⟩
    ext ω
    simp [hu, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_union]
    by_cases h : ω ∈ T <;> simp [h]

private lemma join_le (hm : m ≤ mΩ) {T : Set Ω} (hT : MeasurableSet T) :
    m ⊔ generateFrom {T} ≤ mΩ :=
  sup_le hm (generateFrom_le fun _ ht => Set.mem_singleton_iff.mp ht ▸ hT)

private lemma condExp_join_observed [IsFiniteMeasure μ] (hm : m ≤ mΩ) {T : Set Ω}
    (hT : MeasurableSet T) {Y₀ Y₁ : Ω → ℝ} (h₀ : Integrable Y₀ μ) (h₁ : Integrable Y₁ μ)
    (hign₀ : μ[Tᶜ.indicator Y₀ | m] =ᵐ[μ] μ[Tᶜ.indicator 1 | m] * μ[Y₀ | m])
    (hign₁ : μ[T.indicator Y₁ | m] =ᵐ[μ] μ[T.indicator 1 | m] * μ[Y₁ | m]) :
    μ[observed T Y₀ Y₁ | m ⊔ generateFrom {T}] =ᵐ[μ]
      observed T (μ[Y₀ | m]) (μ[Y₁ | m]) := by
  have hTj : MeasurableSet[m ⊔ generateFrom {T}] T :=
    (show generateFrom ({T} : Set (Set Ω)) ≤ m ⊔ generateFrom {T} from le_sup_right) T
      (measurableSet_generateFrom (Set.mem_singleton T))
  have hobs : Integrable (observed T Y₀ Y₁) μ :=
    (h₁.indicator hT).add (h₀.indicator hT.compl)
  have hreg : Integrable (observed T (μ[Y₀ | m]) (μ[Y₁ | m])) μ :=
    (integrable_condExp.indicator hT).add (integrable_condExp.indicator hT.compl)
  have hregm : StronglyMeasurable[m ⊔ generateFrom {T}]
      (observed T (μ[Y₀ | m]) (μ[Y₁ | m])) :=
    ((stronglyMeasurable_condExp.mono le_sup_left).indicator hTj).add
      ((stronglyMeasurable_condExp.mono le_sup_left).indicator hTj.compl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (join_le hm hT) hobs
    (fun _ _ _ => hreg.integrableOn) ?_ hregm.aestronglyMeasurable).symm
  intro s hs _
  obtain ⟨a, b, ha, hb, rfl⟩ := measurableSet_join_cases hs
  have arm {S u : Set Ω} (hS : MeasurableSet S) (hu : MeasurableSet[m] u)
      {f : Ω → ℝ} (hf : Integrable f μ)
      (hign : μ[S.indicator f | m] =ᵐ[μ] μ[S.indicator 1 | m] * μ[f | m]) :
      ∫ ω in S ∩ u, μ[f | m] ω ∂μ = ∫ ω in S ∩ u, f ω ∂μ := by
    rw [Set.inter_comm S u, ← setIntegral_indicator hS, ← setIntegral_indicator hS,
      ← setIntegral_condExp hm (integrable_condExp.indicator hS) hu,
      ← setIntegral_condExp hm (hf.indicator hS) hu]
    apply setIntegral_congr_ae (hm _ hu)
    have hp := condExp_mul_of_stronglyMeasurable_right (μ := μ) (m := m)
      (f := S.indicator (1 : Ω → ℝ)) (g := μ[f | m]) stronglyMeasurable_condExp
      (indicator_mul S (μ[f | m]) ▸ integrable_condExp.indicator hS)
      ((integrable_const (1 : ℝ)).indicator hS)
    rw [← indicator_mul] at hp
    exact (hp.trans hign.symm).mono fun ω h _ => h
  have hA := hT.inter (hm _ ha)
  have hB := hT.compl.inter (hm _ hb)
  have hdis : Disjoint (T ∩ a) (Tᶜ ∩ b) :=
    disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
  have treated (f g : Ω → ℝ) :
      ∫ ω in T ∩ a, observed T f g ω ∂μ = ∫ ω in T ∩ a, g ω ∂μ :=
    setIntegral_congr_fun hA fun ω hw => by simp [observed, hw.1]
  have control (f g : Ω → ℝ) :
      ∫ ω in Tᶜ ∩ b, observed T f g ω ∂μ = ∫ ω in Tᶜ ∩ b, f ω ∂μ :=
    setIntegral_congr_fun hB fun ω hw => by simp [observed, Set.notMem_of_mem_compl hw.1]
  rw [setIntegral_union hdis hB hreg.integrableOn hreg.integrableOn,
    setIntegral_union hdis hB hobs.integrableOn hobs.integrableOn,
    treated, control, treated, control, arm hT ha h₁ hign₁, arm hT.compl hb h₀ hign₀]

private lemma indicator_one_compl (T : Set Ω) :
    Tᶜ.indicator (1 : Ω → ℝ) = 1 - T.indicator 1 := by
  funext ω
  by_cases h : ω ∈ T <;> simp [h]

private lemma observed_eq_affine (T : Set Ω) (f g : Ω → ℝ) (ω : Ω) :
    observed T f g ω = f ω + T.indicator (1 : Ω → ℝ) ω * (g ω - f ω) := by
  by_cases h : ω ∈ T <;> simp [observed, h]

private lemma condExp_observed [IsFiniteMeasure μ] (hm : m ≤ mΩ) {T : Set Ω}
    (hT : MeasurableSet T) {Y₀ Y₁ : Ω → ℝ} (h₀ : Integrable Y₀ μ) (h₁ : Integrable Y₁ μ)
    (hjoin : μ[observed T Y₀ Y₁ | m ⊔ generateFrom {T}] =ᵐ[μ]
      observed T (μ[Y₀ | m]) (μ[Y₁ | m])) :
    μ[observed T Y₀ Y₁ | m] =ᵐ[μ] μ[Y₀ | m] + μ[T.indicator 1 | m] * μ[Y₁ - Y₀ | m] := by
  let W : Ω → ℝ := T.indicator 1
  let d : Ω → ℝ := μ[Y₁ | m] - μ[Y₀ | m]
  have hW : Integrable W μ := (integrable_const 1).indicator hT
  have hd : Integrable d μ := integrable_condExp.sub integrable_condExp
  have hWd : Integrable (W * d) μ := by
    rw [← indicator_mul]
    exact hd.indicator hT
  have hlin : observed T (μ[Y₀ | m]) (μ[Y₁ | m]) = μ[Y₀ | m] + W * d :=
    funext (observed_eq_affine T _ _)
  have hreg := (condExp_condExp_of_le (μ := μ) (f := observed T Y₀ Y₁) le_sup_left
    (join_le hm hT)).symm.trans (condExp_congr_ae (m := m) hjoin)
  rw [hlin] at hreg
  have h₀c : Integrable (μ[Y₀ | m]) μ := integrable_condExp
  have hsplit := condExp_add h₀c hWd m
  have hfix := condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp h₀c
  rw [hfix] at hsplit
  have hpull := condExp_mul_of_stronglyMeasurable_right
    (stronglyMeasurable_condExp.sub stronglyMeasurable_condExp : StronglyMeasurable[m] d) hWd hW
  filter_upwards [hreg, hsplit, hpull, condExp_sub h₁ h₀ m] with ω hregω hs hp hdω
  simp only [hregω, hs, hp, d, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, hdω]
  rfl

private lemma ae_propensity_bounds [IsFiniteMeasure μ] (hm : m ≤ mΩ) {T : Set Ω}
    (hT : MeasurableSet T) :
    ∀ᵐ ω ∂μ, 0 ≤ μ[T.indicator (1 : Ω → ℝ) | m] ω ∧ μ[T.indicator (1 : Ω → ℝ) | m] ω ≤ 1 := by
  have hW : Integrable (T.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hT
  have hW0 : (0 : Ω → ℝ) ≤ T.indicator 1 := fun ω => by
    by_cases h : ω ∈ T <;> simp [h]
  have hW1 : T.indicator (1 : Ω → ℝ) ≤ fun _ => 1 := fun ω => by
    by_cases h : ω ∈ T <;> simp [h]
  have h0 := condExp_nonneg (m := m) (μ := μ) (Eventually.of_forall hW0)
  have h1 := condExp_mono (m := m) hW (integrable_const (1 : ℝ)) (Eventually.of_forall hW1)
  rw [condExp_const hm] at h1
  filter_upwards [h0, h1] with ω h₀ h₁
  exact ⟨h₀, h₁⟩

private lemma memLp_residual_mul [IsFiniteMeasure μ] (hm : m ≤ mΩ) {T : Set Ω}
    (hT : MeasurableSet T) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun ω => (T.indicator 1 ω - μ[T.indicator 1 | m] ω) * f ω) 2 μ := by
  have hW : Measurable (T.indicator (1 : Ω → ℝ)) := measurable_const.indicator hT
  have he : StronglyMeasurable (μ[T.indicator (1 : Ω → ℝ) | m]) :=
    stronglyMeasurable_condExp.mono hm
  refine hf.norm.mono' ((hW.aestronglyMeasurable.sub he.aestronglyMeasurable).mul
    hf.aestronglyMeasurable) ?_
  filter_upwards [ae_propensity_bounds hm hT] with ω hω
  change ‖(T.indicator 1 ω - μ[T.indicator 1 | m] ω) * f ω‖ ≤ ‖f ω‖
  rw [norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_eq_abs, abs_le]
  by_cases h : ω ∈ T <;> simp [h] <;> constructor <;> linarith [hω.1, hω.2]

private lemma overlap_bounds [IsProbabilityMeasure μ] {T : Set Ω} {e f : Ω → ℝ}
    (hf : MemLp f 2 μ) (hwf : MemLp (fun ω => (T.indicator 1 ω - e ω) * f ω) 2 μ)
    {η : ℝ} (hη : 0 < η) (he : ∀ᵐ ω ∂μ, η ≤ e ω ∧ e ω ≤ 1 - η) :
    (∫ ω, ((T.indicator 1 ω - e ω) * f ω) ^ 2 ∂μ) / (1 - η) ^ 2 ≤
      (∫ ω, f ω ^ 2 ∂μ) ∧
    (∫ ω, f ω ^ 2 ∂μ) ≤ (∫ ω, ((T.indicator 1 ω - e ω) * f ω) ^ 2 ∂μ) / η ^ 2 := by
  obtain ⟨ω, hlo, hhi⟩ := he.exists
  have hη' : 0 < 1 - η := by linarith
  rw [div_le_iff₀ (sq_pos_of_pos hη'), le_div_iff₀ (sq_pos_of_pos hη), mul_comm _ ((1 - η) ^ 2),
    mul_comm _ (η ^ 2), ← integral_const_mul, ← integral_const_mul]
  have hpoint : ∀ᵐ ω ∂μ, η ^ 2 ≤ (T.indicator 1 ω - e ω) ^ 2 ∧
      (T.indicator 1 ω - e ω) ^ 2 ≤ (1 - η) ^ 2 := by
    filter_upwards [he] with x hx
    by_cases ht : x ∈ T
    · simp only [Set.indicator_of_mem ht, Pi.one_apply]
      exact ⟨pow_le_pow_left₀ hη.le (by linarith [hx.2]) _,
        pow_le_pow_left₀ (by linarith [hx.2]) (by linarith [hx.1]) _⟩
    · simp only [Set.indicator_of_notMem ht, zero_sub, neg_sq]
      exact ⟨pow_le_pow_left₀ hη.le hx.1 _, pow_le_pow_left₀ (hη.le.trans hx.1) hx.2 _⟩
  constructor
  · refine integral_mono_ae hwf.integrable_sq (hf.integrable_sq.const_mul _) ?_
    filter_upwards [hpoint] with x hx
    simpa only [mul_pow] using mul_le_mul_of_nonneg_right hx.2 (sq_nonneg (f x))
  · refine integral_mono_ae (hf.integrable_sq.const_mul _) hwf.integrable_sq ?_
    filter_upwards [hpoint] with x hx
    simpa only [mul_pow] using mul_le_mul_of_nonneg_right hx.1 (sq_nonneg (f x))

/-- **Robinson decomposition and the population R-loss** (Nie and Wager, eqs. 1, 2 and 12).
Let `Y` be the observed outcome under consistency and suppose the pair of integrable potential
outcomes is conditionally independent of treatment given the covariate σ-algebra `m`. Assume
`Y ∈ L²`. Write `p = E[1_T | m]` and `τ* = E[Y₁ - Y₀ | m]`. Then:

* `E[Y | m] = E[Y₀ | m] + p τ*` and `Y - E[Y | m] = (1_T - p) τ* + ε` almost surely,
  where `ε = Y - {E[Y₀ | m] + 1_T τ*}` almost surely and `E[ε | m,T] = 0` almost surely;
* the excess R-loss of any square-integrable `m`-measurable candidate `τ` is
  `E[((1_T - p)(τ - τ*))²]`, hence nonnegative (no overlap needed). `IsMinOn` records the
  loss comparison to every candidate; `τ*` itself belongs to the candidate class if and
  only if it is square-integrable;
* if `η ≤ p ≤ 1 - η` almost surely for `η > 0`, then `τ*` belongs to the candidate class and
  uniquely minimizes the R-loss up to almost-sure equality, with the two-sided comparison of
  regret and mean square error using `(1 - η)⁻²` and `η⁻²`.

Without overlap, `τ*` is an admissible minimizer whenever it is itself square-integrable
(e.g. if both potential outcomes are square-integrable). Observed `Y ∈ L²` alone cannot
ensure this: take nobody treated, `Y₀ = 0`, and `Y₁` an `m`-measurable integrable variable
with infinite second moment. Then `Y = 0` but the CATE is `Y₁` almost surely. No sample or
fitted nuisance functions enter this population result.

Source: X. Nie and S. Wager, *Quasi-oracle estimation of heterogeneous treatment effects*,
Biometrika **108** (2021), 299–319. <https://doi.org/10.1093/biomet/asaa076> -/
theorem robinson_decomposition_and_r_loss [IsProbabilityMeasure μ] [StandardBorelSpace Ω]
    (hm : m ≤ mΩ) {T : Set Ω} (hT : MeasurableSet T) {Y₀ Y₁ : Ω → ℝ}
    (h₀ : Measurable Y₀) (h₁ : Measurable Y₁) (hi₀ : Integrable Y₀ μ) (hi₁ : Integrable Y₁ μ)
    (hign : CondIndepFun m hm (T.indicator (1 : Ω → ℝ)) (fun ω => (Y₀ ω, Y₁ ω)) μ)
    (hY : MemLp (observed T Y₀ Y₁) 2 μ) :
    let Y := observed T Y₀ Y₁
    let W : Ω → ℝ := T.indicator 1
    let p := μ[W | m]
    let τstar := μ[Y₁ - Y₀ | m]
    let mT := m ⊔ generateFrom {T}
    let ε := Y - (μ[Y₀ | m] + W * τstar)
    μ[Y | m] =ᵐ[μ] μ[Y₀ | m] + p * τstar ∧
    (Y - μ[Y | m]) =ᵐ[μ] (W - p) * τstar + ε ∧
    μ[ε | mT] =ᵐ[μ] 0 ∧
    (∀ τ : Ω → ℝ, StronglyMeasurable[m] τ → MemLp τ 2 μ →
      rLoss μ m T Y τ - rLoss μ m T Y τstar =
        (∫ ω, ((W ω - p ω) * (τ ω - τstar ω)) ^ 2 ∂μ)) ∧
    IsMinOn (rLoss μ m T Y) {τ | StronglyMeasurable[m] τ ∧ MemLp τ 2 μ} τstar ∧
    (τstar ∈ {τ | StronglyMeasurable[m] τ ∧ MemLp τ 2 μ} ↔ MemLp τstar 2 μ) ∧
    ∀ η : ℝ, 0 < η → (∀ᵐ ω ∂μ, η ≤ p ω ∧ p ω ≤ 1 - η) →
      MemLp τstar 2 μ ∧
      ∀ τ : Ω → ℝ, StronglyMeasurable[m] τ → MemLp τ 2 μ →
        let regret := rLoss μ m T Y τ - rLoss μ m T Y τstar
        (rLoss μ m T Y τ = rLoss μ m T Y τstar ↔ τ =ᵐ[μ] τstar) ∧
        regret / (1 - η) ^ 2 ≤ (∫ ω, (τ ω - τstar ω) ^ 2 ∂μ) ∧
        (∫ ω, (τ ω - τstar ω) ^ 2 ∂μ) ≤ regret / η ^ 2 := by
  intro Y W p τstar mT ε
  have hmT : mT ≤ mΩ := join_le hm hT
  have hT' : MeasurableSet[mT] T :=
    (show generateFrom ({T} : Set (Set Ω)) ≤ mT from le_sup_right) T
      (measurableSet_generateFrom (Set.mem_singleton T))
  have hind₀ : CondIndepFun m hm (Tᶜ.indicator (1 : Ω → ℝ)) Y₀ μ := by
    rw [indicator_one_compl T]
    exact hign.comp (measurable_const.sub measurable_id) measurable_fst
  have hind₁ : CondIndepFun m hm W Y₁ μ :=
    hign.comp measurable_id measurable_snd
  have hjoin := condExp_join_observed hm hT hi₀ hi₁
    (condExp_indicator_factor hm hT.compl h₀ hi₀ hind₀)
    (condExp_indicator_factor hm hT h₁ hi₁ hind₁)
  have hmean : μ[Y | m] =ᵐ[μ] μ[Y₀ | m] + p * τstar :=
    condExp_observed hm hT hi₀ hi₁ hjoin
  let fit (τ : Ω → ℝ) : Ω → ℝ := μ[Y | m] + (W - p) * τ
  have haffine : μ[Y | mT] =ᵐ[μ] μ[Y₀ | m] + W * τstar := by
    filter_upwards [hjoin, condExp_sub hi₁ hi₀ m] with ω hj hτ
    change μ[Y | mT] ω = _ at hj
    change τstar ω = _ at hτ
    rw [hj, observed_eq_affine, Pi.add_apply, Pi.mul_apply, hτ, Pi.sub_apply]
  have hfit : μ[Y | mT] =ᵐ[μ] fit τstar := by
    filter_upwards [haffine, hmean] with ω ha hh
    simp only [fit, ha, hh, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    ring
  have hdecomp : (Y - μ[Y | m]) =ᵐ[μ] (W - p) * τstar + ε := by
    filter_upwards [hmean] with ω hh
    simp only [ε, hh, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  have hε : μ[ε | mT] =ᵐ[μ] 0 := by
    have hres : ε =ᵐ[μ] Y - μ[Y | mT] := Filter.EventuallyEq.rfl.sub haffine.symm
    have hYi : Integrable Y μ := hY.integrable one_le_two
    have hci : Integrable (μ[Y | mT]) μ := integrable_condExp
    exact (condExp_congr_ae hres).trans ((condExp_sub hYi hci mT).trans (by
      rw [condExp_of_stronglyMeasurable hmT stronglyMeasurable_condExp hci, sub_self]))
  have hcondLp : MemLp (μ[Y | mT]) 2 μ := hY.condExp one_le_two
  have hfitLp : MemLp (fit τstar) 2 μ := MemLp.ae_eq hfit hcondLp
  have hmLp : MemLp (μ[Y | m]) 2 μ := hY.condExp one_le_two
  have hwτstar : MemLp ((W - p) * τstar) 2 μ := by
    have h := hfitLp.sub hmLp
    simpa only [fit, add_sub_cancel_left] using h
  have hregret (τ : Ω → ℝ) (ht : StronglyMeasurable[m] τ) (hti : MemLp τ 2 μ) :
      rLoss μ m T Y τ - rLoss μ m T Y τstar =
        (∫ ω, ((W ω - p ω) * (τ ω - τstar ω)) ^ 2 ∂μ) := by
    have hsub : m ≤ mT := le_sup_left
    have hmSM : StronglyMeasurable[m] (μ[Y | m]) := stronglyMeasurable_condExp
    have hpSM : StronglyMeasurable[m] p := stronglyMeasurable_condExp
    have hWSM : StronglyMeasurable[mT] W := stronglyMeasurable_const.indicator hT'
    have hpred : StronglyMeasurable[mT] (fit τ) :=
      (hmSM.mono hsub).add ((hWSM.sub (hpSM.mono hsub)).mul (ht.mono hsub))
    have hpredi : MemLp (fit τ) 2 μ := hmLp.add (memLp_residual_mul hm hT hti)
    have heq := integral_sq_sub_eq_integral_sq_sub_condExp_add hmT hY hpredi hpred
    have hbase : (∫ ω, (Y ω - μ[Y | mT] ω) ^ 2 ∂μ) = rLoss μ m T Y τstar := by
      unfold rLoss
      apply integral_congr_ae
      filter_upwards [hfit] with ω hw
      simp only [hw, fit, W, p, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      congr 1
      ring
    have hdiff : (∫ ω, (μ[Y | mT] ω - fit τ ω) ^ 2 ∂μ) =
        ∫ ω, ((W ω - p ω) * (τ ω - τstar ω)) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hfit] with ω hw
      simp only [hw, fit, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      ring
    have hloss : (∫ ω, (Y ω - fit τ ω) ^ 2 ∂μ) = rLoss μ m T Y τ := by
      unfold rLoss
      congr 1
      funext ω
      simp only [fit, W, p, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
      congr 1
      ring
    rw [hloss, hbase, hdiff] at heq
    linarith
  have hmτ : StronglyMeasurable[m] τstar := stronglyMeasurable_condExp
  refine ⟨hmean, hdecomp, hε, hregret, isMinOn_iff.mpr ?_,
    ⟨fun h => h.2, fun h => ⟨hmτ, h⟩⟩, ?_⟩
  · intro τ ⟨ht, hti⟩
    have hnn : 0 ≤ ∫ ω, ((W ω - p ω) * (τ ω - τstar ω)) ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    linarith [hregret τ ht hti]
  · intro η hη hov
    have hres : ∀ᵐ ω ∂μ, η ≤ ‖W ω - p ω‖ := by
      filter_upwards [hov] with ω hv
      rw [Real.norm_eq_abs]
      by_cases h : ω ∈ T
      · have hle : η ≤ 1 - p ω := by linarith [hv.2]
        have hp : 0 ≤ 1 - p ω := hη.le.trans hle
        simpa [W, h, abs_of_nonneg hp] using hle
      · simpa [W, h, abs_of_nonneg (hη.le.trans hv.1)] using hv.1
    have hτi : MemLp τstar 2 μ := by
      refine (hwτstar.norm.const_mul η⁻¹).mono' (hmτ.mono hm).aestronglyMeasurable ?_
      filter_upwards [hres] with ω hw
      simp only [Pi.mul_apply, Pi.sub_apply, norm_mul]
      calc ‖τstar ω‖ = η⁻¹ * (η * ‖τstar ω‖) := by field_simp [hη.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) (inv_nonneg.mpr hη.le)
    refine ⟨hτi, fun τ ht hti => ?_⟩
    have hd := hti.sub hτi
    have hw := memLp_residual_mul hm hT hd
    have hbounds := overlap_bounds hd hw hη hov
    have hr := hregret τ ht hti
    change _ ∧ _ / _ ≤ _ ∧ _ ≤ _ / _
    rw [hr]
    refine ⟨?_, hbounds⟩
    constructor
    · intro heq
      have hzero : ∫ ω, (τ ω - τstar ω) ^ 2 ∂μ = 0 := by
        have hupper : (∫ ω, (τ ω - τstar ω) ^ 2 ∂μ) ≤
            (∫ ω, ((W ω - p ω) * (τ ω - τstar ω)) ^ 2 ∂μ) / η ^ 2 := hbounds.2
        rw [← hr, heq, sub_self, zero_div] at hupper
        exact le_antisymm hupper (integral_nonneg fun _ => sq_nonneg _)
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (τ ω - τstar ω))
        hd.integrable_sq).mp hzero] with ω hω
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
    · intro h
      have hz : (∫ ω, ((W ω - p ω) * (τ ω - τstar ω)) ^ 2 ∂μ) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [h] with ω hw
        simp [hw]
      linarith

end MathlibExt.Probability.Causality
