/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BetaMoments
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
import MathlibExt.Probability.Distributions.BetaMeasurable
import MathlibExt.MeasureTheory.Measure.MomentDeterminacy
import Mathlib.Tactic

/-!
# Identifying a beta mixing law from one sequence of predictions

In a Bernoulli mixture, next-success probabilities along an all-success run give successive
ratios of moments. Even following a fixed history, these ratios determine the prior up to
scale on the set where that history has positive likelihood. Endpoint atoms ruled out by the
history are precisely what those predictions cannot recover.
-/

noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace ProbabilityTheory.BernoulliPrediction

private abbrev lik (s f : ℕ) (x : ℝ) := x ^ s * (1 - x) ^ f
private abbrev evidence (μ : Measure ℝ) (s f : ℕ) := ∫ x, lik s f x ∂μ

/-- **Next-success probability in a Bernoulli mixture.**
For a mixing law on $[0,1]$, a specified history of $s$ successes and $f$ failures has
likelihood $x^s(1-x)^f$ given success parameter $x$. The chance of another success is the
ratio of the history probabilities with and without that last success. At a null history
the ratio is assigned zero; it is not a conditional prediction there.

Source: S. Fortini and S. Petrone, *Exchangeability, prediction and predictive modeling in
Bayesian statistics*, [§3.1, Example 3.2, p. 15](https://arxiv.org/pdf/2402.10126v2#page=15),
identify next-success probability with the posterior mean of the Bernoulli parameter. -/
@[expose] public def nextSuccess (μ : Measure ℝ) (s f : ℕ) : ℝ :=
  (∫ x, x ^ (s + 1) * (1 - x) ^ f ∂μ) / ∫ x, x ^ s * (1 - x) ^ f ∂μ

private lemma beta_pos_mass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s f : ℕ) :
    0 < evidence (betaMeasure a b) s f := by
  rw [evidence, integral_pow_mul_one_sub_pow_betaMeasure ha hb]
  exact div_pos (beta_pos (by positivity) (by positivity)) (beta_pos ha hb)

private lemma beta_rule {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s f : ℕ) :
    nextSuccess (betaMeasure a b) s f = (a + s) / (a + b + s + f) := by
  rw [nextSuccess, integral_pow_mul_one_sub_pow_betaMeasure ha hb,
    integral_pow_mul_one_sub_pow_betaMeasure ha hb, Nat.cast_succ, ← add_assoc,
    beta_add_one_left (by positivity) (by positivity)]
  have h₁ := (beta_pos ha hb).ne'
  have h₂ := (beta_pos (by positivity : 0 < a + s) (by positivity : 0 < b + f)).ne'
  field_simp; ring

private abbrev seed (s f : ℕ) := {x : ℝ | (s = 0 ∨ x ≠ 0) ∧ (f = 0 ∨ x ≠ 1)}
private lemma seed_meas (s f : ℕ) : MeasurableSet (seed s f) := by
  unfold seed; by_cases hs : s = 0 <;> by_cases hf : f = 0 <;> simp [hs, hf] <;> measurability

private abbrev w (s f : ℕ) (x : ℝ) := ENNReal.ofReal (lik s f x)
private abbrev tilt (μ : Measure ℝ) (s f : ℕ) := μ.withDensity (w s f)
private lemma wm (s f : ℕ) : Measurable (w s f) := by unfold w lik; fun_prop
private lemma nonneg_lik {x : ℝ} (hx : x ∈ Icc 0 1) (s f : ℕ) : 0 ≤ lik s f x :=
  mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.2 hx.2) _)
private lemma wpos_iff {x : ℝ} (hx : x ∈ Icc 0 1) (s f : ℕ) :
    w s f x ≠ 0 ↔ x ∈ seed s f := by
  by_cases h0 : x = 0
  · subst x; by_cases hs : s = 0 <;> simp [w, lik, seed, hs]
  by_cases h1 : x = 1
  · subst x; by_cases hf : f = 0 <;> simp [w, lik, seed, hf]
  have hl : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h0)
  have hr : 0 < 1 - x := sub_pos.2 (lt_of_le_of_ne hx.2 h1)
  simp [w, lik, seed, h0, h1, mul_pos (pow_pos hl _) (pow_pos hr _)]

private lemma tilted_moment {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) (s f n : ℕ) :
    ∫ x, x ^ n ∂tilt μ s f = evidence μ (s + n) f := by
  rw [tilt, integral_withDensity_eq_integral_toReal_smul (wm s f)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae; filter_upwards [hμ] with x hx
  rw [w, ENNReal.toReal_ofReal (nonneg_lik hx _ _), smul_eq_mul]; unfold lik; rw [pow_add]; ring

private lemma undo_tilt {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) (s f : ℕ) :
    (tilt μ s f).withDensity (fun x ↦ (w s f x)⁻¹) = μ.restrict (seed s f) := by
  rw [tilt, ← withDensity_mul μ (wm s f) (wm s f).fun_inv,
    ← withDensity_indicator_one (seed_meas s f)]
  apply withDensity_congr_ae; filter_upwards [hμ] with x hx
  by_cases h : x ∈ seed s f
  · rw [indicator_of_mem h]
    exact ENNReal.mul_inv_cancel ((wpos_iff hx s f).2 h) ENNReal.ofReal_ne_top
  · simp only [indicator_of_notMem h, Pi.mul_apply]
    rw [not_ne_iff.1 (mt (wpos_iff hx s f).1 h), zero_mul]

private lemma finite_tilt {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (s f : ℕ) : IsFiniteMeasure (tilt μ s f) := by
  apply isFiniteMeasure_of_le μ; nth_rw 2 [← withDensity_one (μ := μ)]
  apply withDensity_mono; filter_upwards [hμ] with x hx
  change ENNReal.ofReal _ ≤ 1; apply ENNReal.ofReal_le_one.2
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hx.1 hx.2)
    (pow_nonneg (sub_nonneg.2 hx.2) _)).trans
    (by simpa using pow_le_one₀ (n := f) (sub_nonneg.2 hx.2) (by linarith [hx.1]))

private lemma beta_mem {a b : ℝ} : ∀ᵐ x ∂betaMeasure a b, x ∈ Icc (0 : ℝ) 1 :=
  (ae_mem_Ioo_betaMeasure a b).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩

private lemma beta_seed {a b : ℝ} (s f : ℕ) :
    (betaMeasure a b).restrict (seed s f) = betaMeasure a b :=
  Measure.restrict_eq_self_of_ae_mem ((ae_mem_Ioo_betaMeasure a b).mono fun _ hx ↦
    ⟨Or.inr hx.1.ne', Or.inr hx.2.ne⟩)

private lemma restricted_ev (μ : Measure ℝ) (s f n : ℕ) :
    evidence (μ.restrict (seed s f)) (s + n) f = evidence μ (s + n) f := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx; change ¬((s = 0 ∨ x ≠ 0) ∧ (f = 0 ∨ x ≠ 1)) at hx
  by_cases h : s = 0 ∨ x ≠ 0
  · have hf := not_or.mp (fun h' ↦ hx ⟨h, h'⟩); simp_all [lik]
  · obtain ⟨hs, hx'⟩ := not_or.mp h; have : x = 0 := not_ne_iff.1 hx'; subst x
    simp [lik, hs]

/-- **What predictions after a fixed Bernoulli history identify.**
Fix positive beta shapes $a,b$, and begin with a specified history of $s$ successes and $f$
failures. Suppose the next-success predictions after $n$ additional successes, for every
$n\ge0$, have the beta form $(a+s+n)/(a+b+s+f+n)$. This holds exactly when the restriction
of the prior to the parameters compatible with the initial history is a positive multiple
of $\operatorname{Beta}(a,b)$. An initial success excludes $0$, and an initial failure
excludes $1$; no other prior mass is invisible. The prior can be any finite measure carried
by $[0,1]$: predictive ratios do not depend on its overall positive scale.

Sources:
- P. Diaconis and D. Ylvisaker, [*Conjugate Priors for Exponential Families*, Theorem 5,
  proof, p. 280](https://www.cs.columbia.edu/~blei/fogm/readings/DiaconisYlvisaker1979.pdf#page=12),
  use the all-success case to determine the moments. The fixed-history restriction up to scale
  and its exact endpoint ambiguity are derived here.
- S. Fortini and S. Petrone, [*Exchangeability, prediction and predictive modeling in Bayesian
  statistics*, Example 3.8, p. 19](https://arxiv.org/pdf/2402.10126v2#page=19), give the
  two-color urn rule and its beta mixing law. -/
public theorem nextSuccess_after_history_iff {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s f : ℕ) :
    (∀ n : ℕ, nextSuccess μ (s + n) f = (a + (s + n : ℕ)) / (a + b + (s + n : ℕ) + f)) ↔
    ∃ c : ℝ≥0, 0 < c ∧ μ.restrict {x : ℝ | (s = 0 ∨ x ≠ 0) ∧ (f = 0 ∨ x ≠ 1)} =
      c • betaMeasure a b := by
  let B := betaMeasure a b
  have := isProbabilityMeasureBeta ha hb
  have heB (k) : 0 < evidence B k f := beta_pos_mass ha hb k f
  have bmem : ∀ᵐ x ∂B, x ∈ Icc (0 : ℝ) 1 := beta_mem
  constructor
  · intro h
    have ratio (n : ℕ) : evidence μ ((s + n) + 1) f / evidence μ (s + n) f =
        evidence B ((s + n) + 1) f / evidence B (s + n) f := (h n).trans (beta_rule ha hb _ f).symm
    have hden (n : ℕ) : 0 < evidence μ (s + n) f := by
      have hz := h n; unfold nextSuccess at hz
      apply lt_of_le_of_ne (integral_nonneg_of_ae (hμ.mono fun x hx ↦ nonneg_lik hx _ _))
      intro he; rw [← he, div_zero] at hz; exact (ne_of_lt (by positivity)) hz
    let c : ℝ≥0 := ⟨evidence μ s f / evidence B s f,
      div_nonneg (by simpa using (hden 0).le) (heB s).le⟩
    have hc : 0 < c := by change 0 < _ / _; exact div_pos (by simpa using hden 0) (heB s)
    have moments (n : ℕ) : evidence μ (s + n) f = (c : ℝ) * evidence B (s + n) f := by
      induction n with
      | zero =>
        change evidence μ s f = evidence μ s f / evidence B s f * evidence B s f
        rw [div_mul_cancel₀ _ (heB s).ne']
      | succ n ih =>
        have eq := (div_eq_div_iff (hden n).ne' (heB _).ne').1 (ratio n)
        rw [ih] at eq; apply mul_right_cancel₀ (heB (s + n)).ne'; linear_combination eq
    have hm := finite_tilt hμ s f
    have hB := finite_tilt bmem s f
    have same : tilt μ s f = c • tilt B s f := by
      apply ext_of_forall_integral_pow_eq_of_compl_Icc (a := 0) (b := 1)
      · exact ae_iff.1 ((withDensity_absolutelyContinuous μ _).ae_le hμ)
      · rw [smul_apply]
        have z : (tilt B s f) (Icc (0 : ℝ) 1)ᶜ = 0 :=
          ae_iff.1 ((withDensity_absolutelyContinuous B (w s f)).ae_le bmem)
        change _ • _ = 0; rw [z, smul_zero]
      · intro k; rw [integral_smul_nnreal_measure, tilted_moment hμ, tilted_moment bmem]
        exact moments k
    refine ⟨c, hc, ?_⟩
    have eq := congrArg (fun ρ : Measure ℝ ↦ ρ.withDensity (fun x ↦ (w s f x)⁻¹)) same
    change _ = ((c : ℝ≥0∞) • tilt B s f).withDensity _ at eq
    rw [withDensity_smul_measure, undo_tilt hμ, undo_tilt bmem, beta_seed] at eq
    exact eq
  · rintro ⟨c, hc, hrest⟩ n
    have scale (k : ℕ) : evidence μ (s + k) f = (c : ℝ) * evidence B (s + k) f := by
      rw [← restricted_ev μ s f k, hrest]; exact integral_smul_nnreal_measure _ _
    rw [← beta_rule ha hb (s + n) f]
    change evidence μ (s + (n + 1)) f / evidence μ (s + n) f =
      evidence B (s + (n + 1)) f / evidence B (s + n) f
    rw [scale, scale, mul_div_mul_left _ _ (by exact_mod_cast hc.ne' : (c : ℝ) ≠ 0)]

/-- **A single all-success run characterizes the beta prior.**
For a probability law on $[0,1]$ and positive shapes $a,b$, equality to
$\operatorname{Beta}(a,b)$ is equivalent to the next-success probability after $n$ successes
being $(a+n)/(a+b+n)$ for every $n\ge0$, including the prediction before any observations.
No predictions following a failure and no density assumption are needed.

Source: P. Diaconis and D. Ylvisaker, [*Conjugate Priors for Exponential Families*, §4,
Theorem 5, (4.9) and proof, pp. 279–280](https://www.cs.columbia.edu/~blei/fogm/readings/DiaconisYlvisaker1979.pdf#page=12).
Their theorem assumes linear posterior means at all counts for every sample size. Their proof
uses the all-success counts to determine successive moments. Here the shapes are fixed and
the empty-history prediction supplies the first moment. -/
public theorem betaMeasure_iff_all_success {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    μ = betaMeasure a b ↔ ∀ n : ℕ, nextSuccess μ n 0 = (a + n) / (a + b + n) := by
  have := isProbabilityMeasureBeta ha hb
  constructor
  · rintro rfl n; simpa using beta_rule ha hb n 0
  · intro h
    obtain ⟨c, _, he⟩ := (nextSuccess_after_history_iff hμ ha hb 0 0).1 (by simpa using h)
    simp only [true_or, and_self, Set.ofPred_true, Measure.restrict_univ] at he
    have H := congrArg (fun ρ : Measure ℝ ↦ ρ.real univ) he
    simp only [measureReal_nnreal_smul_apply, probReal_univ, mul_one] at H
    simpa only [show c = 1 from NNReal.eq H.symm, one_smul] using he

variable {ι : Type*} [Fintype ι]
private abbrev history (S F : Finset ι) : Set (ℝ × (ι → unitInterval)) :=
  {z | (∀ i ∈ S, (z.2 i : ℝ) ≤ z.1) ∧ ∀ i ∈ F, z.1 < (z.2 i : ℝ)}

omit [Fintype ι] in
private lemma history_meas (S F : Finset ι) : MeasurableSet (history S F) := by
  have h (i : ι) : Measurable (fun z : ℝ × (ι → unitInterval) ↦ (z.2 i : ℝ)) := by fun_prop
  have eq : history S F = (⋂ i ∈ S, {z : ℝ × (ι → unitInterval) | (z.2 i : ℝ) ≤ z.1}) ∩
      (⋂ i ∈ F, {z : ℝ × (ι → unitInterval) | z.1 < (z.2 i : ℝ)}) := by ext; simp [history]
  rw [eq]; exact (S.measurableSet_biInter fun i _ ↦ measurableSet_le (h i) measurable_fst).inter
    (F.measurableSet_biInter fun i _ ↦ measurableSet_lt measurable_fst (h i))

private lemma history_mass (μ : Measure ℝ) (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (S F : Finset ι) (hSF : Disjoint S F) :
    (μ.prod volume).real (history S F) = evidence μ S.card F.card := by
  classical
  rw [measureReal_def, Measure.prod_apply (history_meas S F), evidence,
    integral_eq_lintegral_of_nonneg_ae (hμ.mono fun _ hx ↦ nonneg_lik hx _ _)
      (by unfold lik; fun_prop)]
  congr 1; apply lintegral_congr_ae; filter_upwards [hμ] with x hx
  let θ : unitInterval := ⟨x, hx⟩
  let side (i : ι) : Set unitInterval :=
    (if i ∈ S then Iic θ else univ) ∩ (if i ∈ F then Ioi θ else univ)
  have eq : Prod.mk x ⁻¹' history S F = Set.univ.pi side := by
    rw [show Set.univ.pi side = (S : Set ι).pi (fun _ ↦ Iic θ) ∩
        (F : Set ι).pi (fun _ ↦ Ioi θ) by
      simp only [side, Set.pi_inter_distrib, ← Finset.mem_coe, Set.pi_univ_ite]]
    rfl
  rw [eq, volume_pi_pi]
  have vol (i : ι) : volume (side i) = (if i ∈ S then ENNReal.ofReal x else 1) *
      (if i ∈ F then ENNReal.ofReal (1 - x) else 1) := by
    by_cases hi : i ∈ S
    · have : i ∉ F := Finset.disjoint_left.1 hSF hi
      simp [side, hi, this, θ, unitInterval.volume_Iic]
    · by_cases hf : i ∈ F <;> simp [side, hi, hf, θ, unitInterval.volume_Ioi]
  simp_rw [vol]; rw [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq, Finset.prod_ite_mem_eq]
  simp [lik, ENNReal.ofReal_mul (pow_nonneg hx.1 _), ENNReal.ofReal_pow hx.1,
    ENNReal.ofReal_pow (sub_nonneg.2 hx.2)]

/-- **Prediction in the Bernoulli mixture experiment.**
Draw a parameter from a probability measure on $[0,1]$ and independent uniform $[0,1]$
variables, recording success when the uniform is at most the parameter. Conditional on a
specified disjoint set of successes and failures, a fresh trial's success probability is the ratio
of the integrated likelihoods with and without that success. At null histories both sides
are zero by convention, not a prediction determined by conditioning.

Source: S. Fortini and S. Petrone, *Exchangeability, prediction and predictive modeling in
Bayesian statistics*, [§3.1, Example 3.2, p. 15](https://arxiv.org/pdf/2402.10126v2#page=15),
for the conditionally i.i.d. Bernoulli mixture and next-success prediction. The uniform
sampling construction and the null-history convention are made explicit here. The integral
identity itself does not need the prior to have total mass one. -/
public theorem cond_success_eq_nextSuccess (μ : Measure ℝ)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) (S F : Finset ι) (hSF : Disjoint S F)
    (j : ι) (hjS : j ∉ S) (hjF : j ∉ F) :
    let P := μ.prod (volume : Measure (ι → unitInterval))
    let H := {z : ℝ × (ι → unitInterval) | (∀ i ∈ S, (z.2 i : ℝ) ≤ z.1) ∧
      ∀ i ∈ F, z.1 < (z.2 i : ℝ)}
    (P[{z | (z.2 j : ℝ) ≤ z.1} | H]).toReal = nextSuccess μ S.card F.card := by
  classical
  intro P H
  have he : H ∩ {z | (z.2 j : ℝ) ≤ z.1} = history (insert j S) F := by
    ext z; simp only [history, mem_inter_iff, Set.mem_ofPred_eq, H, Finset.forall_mem_insert]; tauto
  rw [cond_apply (history_meas S F), he, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (P.real (history S F))⁻¹ * P.real (history (insert j S) F) = _
  rw [history_mass μ hμ S F hSF, history_mass μ hμ _ F (Finset.disjoint_insert_left.2 ⟨hjF, hSF⟩),
    Finset.card_insert_of_notMem hjS]; exact (div_eq_inv_mul ..).symm

end ProbabilityTheory.BernoulliPrediction
