/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Statement

@[expose] public section

/-! # Posted-price mechanisms are Bayes-optimal candidates

The lower half of JQ Theorem 1 is witnessed by mechanisms that are BIC and interim IR. This
file proves the generic step "ex-post IC and ex-post IR imply BIC and interim IR" and applies it
to posted prices offered in index order (a fixed-order sequential posted price), computing the
expected revenue under independent laws. The anonymous price is the constant-price case
(`Bridge.lean`), hence `AP(p) ≤ OPT` for every price `p`.

This is the transfer step "a revenue lower bound for a truthful posted-price mechanism is a
lower bound for the Bayes optimum". It does not prove any SPM/AP ratio bound. -/

open MeasureTheory Set Filter Topology Function

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

variable {n : ℕ}

namespace Mechanism

variable (μ : Fin n → Measure ℝ) (M : Mechanism n)

/-- Expresses interim utility of reporting `t` under `M` as `t * interimAlloc - interimPay`. -/
lemma interim_utility_eq (hx : ∀ i t, Integrable (fun v => M.alloc (update v i t) i) (Measure.pi μ))
    (hp : ∀ i t, Integrable (fun v => M.pay (update v i t) i) (Measure.pi μ)) (i : Fin n)
    (t s : ℝ) :
    t * M.interimAlloc μ i s - M.interimPay μ i s =
      ∫ v, (t * M.alloc (update v i s) i - M.pay (update v i s) i) ∂Measure.pi μ := by
  rw [integral_sub ((hx i s).const_mul t) (hp i s), integral_const_mul]
  rfl

/-- Ex-post incentive compatibility (for every profile of the others) implies BIC. -/
theorem isBIC_of_expost
    (hx : ∀ i t, Integrable (fun v => M.alloc (update v i t) i) (Measure.pi μ))
    (hp : ∀ i t, Integrable (fun v => M.pay (update v i t) i) (Measure.pi μ))
    (hic : ∀ i (v : Fin n → ℝ) t t',
      t * M.alloc (update v i t') i - M.pay (update v i t') i ≤
        t * M.alloc (update v i t) i - M.pay (update v i t) i) :
    M.IsBIC μ := by
  intro i
  refine Eventually.of_forall fun t t' => ?_
  rw [interim_utility_eq μ M hx hp, interim_utility_eq μ M hx hp]
  exact integral_mono (((hx i t').const_mul t).sub (hp i t')) (((hx i t).const_mul t).sub (hp i t))
    (fun v => hic i v t t')

/-- Ex-post individual rationality implies interim IR. -/
theorem isInterimIR_of_expost
    (hx : ∀ i t, Integrable (fun v => M.alloc (update v i t) i) (Measure.pi μ))
    (hp : ∀ i t, Integrable (fun v => M.pay (update v i t) i) (Measure.pi μ))
    (hir : ∀ i (v : Fin n → ℝ) t, 0 ≤ t * M.alloc (update v i t) i - M.pay (update v i t) i) :
    M.IsInterimIR μ := by
  intro i
  refine Eventually.of_forall fun t => ?_
  rw [interim_utility_eq μ M hx hp]
  exact integral_nonneg (fun v => hir i v t)

end Mechanism

/-! ## Posted prices in index order -/

/-- Bidder `i` wins the fixed-order posted-price mechanism with prices `pr`: it accepts its own
price (ties accept) and every earlier bidder declined. -/
def spmWins (pr b : Fin n → ℝ) (i : Fin n) : Prop := pr i ≤ b i ∧ ∀ j, j < i → b j < pr j

/-- Offer `pr 0, pr 1, …` in index order; the first bidder whose value is at least its price buys
at that price. -/
noncomputable def spm (pr : Fin n → ℝ) : Mechanism n := by
  classical
  exact { alloc := fun b i => if spmWins pr b i then 1 else 0
          pay := fun b i => if spmWins pr b i then pr i else 0 }

/-- The coordinate sets whose product is the event that bidder `i` wins. -/
def spmSet (pr : Fin n → ℝ) (i j : Fin n) : Set ℝ :=
  if j < i then Iio (pr j) else if j = i then Ici (pr i) else univ

lemma spmWins_iff_mem (pr b : Fin n → ℝ) (i : Fin n) :
    spmWins pr b i ↔ b ∈ univ.pi (spmSet pr i) := by
  simp only [spmWins, Set.mem_pi, Set.mem_univ, true_implies, spmSet]
  constructor
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j < i
    · simp [hj, h2 j hj]
    · by_cases hji : j = i
      · subst hji; simp [h1]
      · simp [hj, hji]
  · intro h
    refine ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩

/-- Each coordinate constraint set `spmSet pr i j` is measurable. -/
lemma measurableSet_spmSet (pr : Fin n → ℝ) (i j : Fin n) : MeasurableSet (spmSet pr i j) := by
  unfold spmSet; split_ifs <;> simp

/-- The winning event `{b | spmWins pr b i}` for buyer `i` is measurable. -/
lemma measurableSet_spmWins (pr : Fin n → ℝ) (i : Fin n) :
    MeasurableSet {b : Fin n → ℝ | spmWins pr b i} := by
  have : {b : Fin n → ℝ | spmWins pr b i} = univ.pi (spmSet pr i) := by
    ext b; exact spmWins_iff_mem pr b i
  rw [this]
  exact MeasurableSet.univ_pi (measurableSet_spmSet pr i)

/-- At most one buyer wins a sequential posted-price mechanism at any profile `b`. -/
lemma spmWins_unique {pr b : Fin n → ℝ} {i k : Fin n} (hi : spmWins pr b i)
    (hk : spmWins pr b k) : i = k := by
  rcases lt_trichotomy i k with h | h | h
  · exact absurd hi.1 (not_le.mpr (hk.2 i h))
  · exact h
  · exact absurd hk.1 (not_le.mpr (hi.2 k h))

/-- Evaluates `(spm pr).alloc b i` as the indicator of `spmWins pr b i`. -/
lemma spm_alloc (pr b : Fin n → ℝ) (i : Fin n) [Decidable (spmWins pr b i)] :
    (spm pr).alloc b i = if spmWins pr b i then 1 else 0 := by
  unfold spm; simp only; congr 1

/-- Evaluates `(spm pr).pay b i` as `pr i` when `spmWins pr b i` and `0` otherwise. -/
lemma spm_pay (pr b : Fin n → ℝ) (i : Fin n) [Decidable (spmWins pr b i)] :
    (spm pr).pay b i = if spmWins pr b i then pr i else 0 := by
  unfold spm; simp only; congr 1

/-- Relates payment and allocation of `spm pr`: `(spm pr).pay b i = pr i * (spm pr).alloc b i`. -/
lemma spm_pay_eq_mul (pr b : Fin n → ℝ) (i : Fin n) :
    (spm pr).pay b i = pr i * (spm pr).alloc b i := by
  classical
  rw [spm_pay, spm_alloc]; split_ifs <;> simp

/-- Writes `(spm pr).alloc · i` as the indicator function of `{b | spmWins pr b i}`. -/
lemma spm_alloc_eq_indicator (pr : Fin n → ℝ) (i : Fin n) :
    (fun b => (spm pr).alloc b i) = {b | spmWins pr b i}.indicator (fun _ => (1 : ℝ)) := by
  classical
  funext b; rw [spm_alloc]; by_cases h : spmWins pr b i <;> simp [h]

/-- The allocation function `b ↦ (spm pr).alloc b i` is measurable. -/
lemma measurable_spm_alloc (pr : Fin n → ℝ) (i : Fin n) :
    Measurable (fun b => (spm pr).alloc b i) := by
  rw [spm_alloc_eq_indicator]
  exact measurable_const.indicator (measurableSet_spmWins pr i)

/-- Every allocation entry `(spm pr).alloc b i` lies in `[0, 1]`. -/
lemma spm_alloc_mem (pr b : Fin n → ℝ) (i : Fin n) :
    0 ≤ (spm pr).alloc b i ∧ (spm pr).alloc b i ≤ 1 := by
  classical
  rw [spm_alloc]; split_ifs <;> norm_num

/-- The sum of allocations of `spm pr` across buyers is at most `1`. -/
lemma spm_sum_alloc_le (pr b : Fin n → ℝ) : ∑ i, (spm pr).alloc b i ≤ 1 := by
  classical
  simp_rw [spm_alloc]
  rw [Finset.sum_boole]
  have : (Finset.univ.filter fun i => spmWins pr b i).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha c hc => spmWins_unique (by simpa using ha) (by simpa using hc)
  exact_mod_cast this

/-- Characterizes when buyer `i` wins `spm pr` after updating coordinate `i` to `t`. -/
lemma spmWins_update_self (pr v : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    spmWins pr (update v i t) i ↔ pr i ≤ t ∧ ∀ j, j < i → v j < pr j := by
  unfold spmWins
  simp only [update_self]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => by simpa [update_of_ne hj.ne] using h2 j hj⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => by simpa [update_of_ne hj.ne] using h2 j hj⟩

/-- Ex-post incentive compatibility of fixed-order posted prices. -/
lemma spm_expost_ic (pr : Fin n → ℝ) (i : Fin n) (v : Fin n → ℝ) (t t' : ℝ) :
    t * (spm pr).alloc (update v i t') i - (spm pr).pay (update v i t') i ≤
      t * (spm pr).alloc (update v i t) i - (spm pr).pay (update v i t) i := by
  classical
  rw [spm_pay_eq_mul, spm_pay_eq_mul, spm_alloc, spm_alloc, spmWins_update_self,
    spmWins_update_self]
  split_ifs with h1 h2 h2
  · simp
  · simp only [mul_one, mul_zero, sub_zero]
    by_contra hlt
    exact h2 ⟨by linarith, h1.2⟩
  · simp only [mul_one, mul_zero, sub_zero]
    linarith [h2.1]
  · simp

/-- Ex-post individual rationality of fixed-order posted prices. -/
lemma spm_expost_ir (pr : Fin n → ℝ) (i : Fin n) (v : Fin n → ℝ) (t : ℝ) :
    0 ≤ t * (spm pr).alloc (update v i t) i - (spm pr).pay (update v i t) i := by
  classical
  rw [spm_pay_eq_mul, spm_alloc, spmWins_update_self]
  split_ifs with h
  · simp only [mul_one]; linarith [h.1]
  · simp

/-- Any bounded measurable function on a product probability space is integrable. -/
lemma integrable_of_bounded_measurable {μ : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ v, |f v| ≤ C) :
    Integrable f (Measure.pi μ) :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall fun v => by
    simpa [Real.norm_eq_abs] using hC v)

variable (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

/-- The updated allocation slice `v ↦ (spm pr).alloc (update v i t) i` is integrable. -/
lemma spm_integrable_alloc_update (pr : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    Integrable (fun v => (spm pr).alloc (update v i t) i) (Measure.pi μ) := by
  classical
  refine integrable_of_bounded_measurable ((measurable_spm_alloc pr i).comp
    (measurable_update' (a := i) |>.comp (measurable_id.prodMk measurable_const))) 1 (fun v => ?_)
  have := spm_alloc_mem pr (update v i t) i
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- The updated payment slice `v ↦ (spm pr).pay (update v i t) i` is integrable. -/
lemma spm_integrable_pay_update (pr : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    Integrable (fun v => (spm pr).pay (update v i t) i) (Measure.pi μ) := by
  simp_rw [spm_pay_eq_mul]
  exact (spm_integrable_alloc_update μ pr i t).const_mul _

/-- The payment function `v ↦ (spm pr).pay v i` of `spm pr` is integrable. -/
lemma spm_integrable_pay (pr : Fin n → ℝ) (i : Fin n) :
    Integrable (fun v => (spm pr).pay v i) (Measure.pi μ) := by
  simp_rw [spm_pay_eq_mul]
  refine Integrable.const_mul ?_ _
  refine integrable_of_bounded_measurable (measurable_spm_alloc pr i) 1 (fun v => ?_)
  have := spm_alloc_mem pr v i
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- Fixed-order posted prices are admissible, BIC and interim IR under any independent laws. -/
theorem spm_isBayesOptimalCandidate (pr : Fin n → ℝ) :
    (spm pr).IsBayesOptimalCandidate μ := by
  refine ⟨⟨fun b i => (spm_alloc_mem pr b i).1, spm_sum_alloc_le pr,
    spm_integrable_alloc_update μ pr, spm_integrable_pay_update μ pr, spm_integrable_pay μ pr⟩,
    ?_, ?_⟩
  · exact Mechanism.isBIC_of_expost μ _ (spm_integrable_alloc_update μ pr)
      (spm_integrable_pay_update μ pr) (spm_expost_ic pr)
  · exact Mechanism.isInterimIR_of_expost μ _ (spm_integrable_alloc_update μ pr)
      (spm_integrable_pay_update μ pr) (spm_expost_ir pr)

/-- Expected revenue of fixed-order posted prices under independent laws:
`∑ᵢ pᵢ · Pr[vᵢ ≥ pᵢ] · ∏_{j<i} Pr[vⱼ < pⱼ]`, written with the coordinate sets `spmSet`. -/
theorem spm_revenue (pr : Fin n → ℝ) :
    (spm pr).revenue μ = ∑ i, pr i * ∏ j, (μ j).real (spmSet pr i j) := by
  unfold Mechanism.revenue
  rw [integral_finsetSum _ (fun i _ => spm_integrable_pay μ pr i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [spm_pay_eq_mul]
  rw [integral_const_mul, spm_alloc_eq_indicator,
    integral_indicator_const _ (measurableSet_spmWins pr i)]
  have hset : {b : Fin n → ℝ | spmWins pr b i} = univ.pi (spmSet pr i) := by
    ext b; exact spmWins_iff_mem pr b i
  rw [hset, smul_eq_mul, mul_one, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp [measureReal_def]

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
