/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.BinomialThinning
public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import MathlibExt.Probability.Process.ImmigrationDeath
import MathlibExt.Analysis.SpecificLimits.PowerSeriesCoeffEqOfAgreeOnReciprocals
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Binomial survival with independent Poisson immigration

The transition acts on arbitrary count distributions. Its generating function gives both the
composition rule and uniqueness of the invariant probability law, without any moment assumption.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter MathlibExt.Probability
open scoped NNReal unitInterval Topology

namespace ProbabilityTheory

/-- Retain each of the items of a count with law `μ` independently with probability `p ∈ [0,1]`,
then add an independent Poisson count of mean `a ≥ 0`: the resulting measure is the convolution
of the binomial thinning of `μ` with `Poisson(a)`. Defined for any measure on the naturals.

Sources: Cloez et al., *Probabilistic and Piecewise Deterministic models in Biology*, §4.1,
Proposition 4.1, https://doi.org/10.1051/proc/201760225; transition notation derived here. -/
noncomputable def thinPoissonImmigration (p : I) (a : ℝ≥0) (μ : Measure ℕ) : Measure ℕ :=
  binomialThinning p μ ∗ poissonMeasure a

/-- The thinning and immigration transition preserves probability normalization, for every
probability measure `μ` on the naturals, retention probability `p ∈ [0,1]` and rate `a ≥ 0`.

Sources: derived here from the Markov property of the binomial kernel and Poisson normalization. -/
instance (p : I) (a : ℝ≥0) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (thinPoissonImmigration p a μ) := by
  unfold thinPoissonImmigration binomialThinning
  infer_instance

/-- If the input is Poisson of mean `r ≥ 0`, independent binomial survival with probability
`p ∈ [0,1]` and independent Poisson immigration of mean `a ≥ 0` give a Poisson count of mean
`p r + a`, including zero rates and both endpoints of the survival probability.

Sources: derived here from Poisson thinning and addition; Cloez et al., §4.1, Proposition 4.1,
https://doi.org/10.1051/proc/201760225. -/
theorem thinPoissonImmigration_poissonMeasure (p : I) (a r : ℝ≥0) :
    thinPoissonImmigration p a (poissonMeasure r) =
      poissonMeasure (unitInterval.toNNReal p * r + a) := by
  rw [thinPoissonImmigration, binomialThinning_poissonMeasure, poissonMeasure_conv_poissonMeasure]

private theorem binomial_pgf (n : ℕ) (p : I) (u : ℝ) :
    (∫ k, (1 - u) ^ k ∂binomial n p) = (1 - (p : ℝ) * u) ^ n := by
  rw [integral_binomial, show 1 - (p : ℝ) * u = (p : ℝ) * (1 - u) + (1 - p) by ring, add_pow]
  rw [Nat.range_succ_eq_Iic]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_eq_mul, mul_pow]
  ring

private theorem poisson_pgf (a : ℝ≥0) (u : ℝ) :
    pgf id (poissonMeasure a) (1 - u) = exp (-(a * u)) := by
  rw [pgf, integral_poissonMeasure]
  have h := (NormedSpace.expSeries_div_hasSum_exp ((a : ℝ) * (1 - u))).mul_left (exp (-a))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h.tsum_eq using 1
  · apply tsum_congr
    intro n
    simp only [id_eq, smul_eq_mul, mul_pow]
    ring
  · congr 1
    ring

private theorem abs_one_sub_le {u : ℝ} (hu : u ∈ Icc 0 1) : |1 - u| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
  linarith [hu.1]

/-- For every probability measure `μ` on the naturals, `p ∈ [0,1]`, `a ≥ 0`, and `0 ≤ u ≤ 1`,
the generating function after thinning and immigration, evaluated at `1-u`, is the input
generating function at `1-pu` multiplied by `exp(-au)`.

Sources: derived here by conditioning on the input count and multiplying generating functions;
Cloez et al., §4.1, Proposition 4.1, https://doi.org/10.1051/proc/201760225. -/
theorem pgf_thinPoissonImmigration (p : I) (a : ℝ≥0) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Icc 0 1) :
    pgf id (thinPoissonImmigration p a μ) (1 - u) =
      pgf id μ (1 - (p : ℝ) * u) * exp (-(a * u)) := by
  have hm : Measurable (fun n : ℕ => (1 - u) ^ n) := measurable_from_nat
  have ht : pgf id (binomialThinning p μ) (1 - u) = pgf id μ (1 - (p : ℝ) * u) := by
    rw [← snd_compProd_binomialKernel, pgf, Measure.snd]
    simp only [id_eq]
    rw [integral_map measurable_snd.aemeasurable
      hm.aestronglyMeasurable, Measure.integral_compProd]
    · simp only [id_eq, binomialKernel_apply, binomial_pgf, pgf]
    · exact integrable_pow_of_abs_le_one measurable_snd (abs_one_sub_le hu)
  rw [← poisson_pgf, ← ht, thinPoissonImmigration, pgf, Measure.conv]
  simp only [id_eq]
  rw [integral_map (measurable_of_countable _).aemeasurable hm.aestronglyMeasurable]
  simp only [pow_add]
  exact integral_prod_mul _ _

private theorem mul_mem {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : x * y ∈ Icc 0 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_mul_of_nonneg_right hx.2 hy.1).trans (by simpa using hy.2)⟩

private theorem summable_mass_pow (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (x : ℝ) (hx : |x| < 1) :
    Summable (fun n : ℕ => ρ.real {n} * x ^ n) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx)
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg measureReal_nonneg]
  exact mul_le_of_le_one_left (by positivity) (by simp)

open MathlibExt.Analysis.SpecificLimits.PowerSeriesCoeffEqOfAgreeOnReciprocalsWanted in
private theorem measure_eq_of_pgf (μ ν : Measure ℕ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ u ∈ Icc (0 : ℝ) 1, pgf id μ (1 - u) = pgf id ν (1 - u)) :
    μ = ν := by
  have he := coeff_eq_of_tsum_eq_on_inv_nat_add_two
    (fun n => μ.real {n}) (fun n => ν.real {n}) (summable_mass_pow μ) (summable_mass_pow ν) (fun n => by
      let x : ℝ := 1 / (n + 2)
      have hx : x ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [x]; positivity, by
        dsimp [x]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
      have hh := h (1 - x) ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩
      have hax : |x| ≤ 1 := (abs_of_nonneg hx.1).trans_le hx.2
      rw [sub_sub_cancel, pgf, pgf,
        integral_countable (integrable_pow_of_abs_le_one (μ := μ) measurable_id hax),
        integral_countable (integrable_pow_of_abs_le_one (μ := ν) measurable_id hax)] at hh
      simpa only [id_eq, smul_eq_mul] using hh)
  apply Measure.ext_of_singleton
  intro n
  rw [← ofReal_measureReal (measure_ne_top μ {n}), ← ofReal_measureReal (measure_ne_top ν {n}),
    he n]

/-- For a probability law `μ`, two successive thinning and immigration steps with retention
probabilities `p,q ∈ [0,1]` and independent Poisson immigrant means `a,b ≥ 0` equal one such
step with retention `qp` and immigrant mean `qa+b`.

Sources: derived here by composing the two count generating functions; Cloez et al., §4.1,
https://doi.org/10.1051/proc/201760225. -/
theorem thinPoissonImmigration_comp (p q : I) (a b : ℝ≥0) (μ : Measure ℕ)
    [IsProbabilityMeasure μ] :
    thinPoissonImmigration q b (thinPoissonImmigration p a μ) =
      thinPoissonImmigration (q * p) (unitInterval.toNNReal q * a + b) μ := by
  apply measure_eq_of_pgf
  intro u hu
  rw [pgf_thinPoissonImmigration _ _ _ hu, pgf_thinPoissonImmigration _ _ _ (mul_mem q.2 hu),
    pgf_thinPoissonImmigration _ _ _ hu, mul_assoc, ← exp_add]
  change pgf id μ (1 - (p : ℝ) * ((q : ℝ) * u)) * _ =
    pgf id μ (1 - ((q : ℝ) * p) * u) * exp (-(((q : ℝ) * a + b) * u))
  congr 2 <;> ring

/-- Given `0 ≤ p < 1`, `a,r ≥ 0`, and `pr+a=r`, a probability measure on the naturals is invariant
under independent binomial thinning with probability `p` and Poisson immigration of mean `a`
if and only if it is `Poisson(r)`. No finite mean of the putative invariant law is assumed.

Sources: derived here by iterating the generating-function equation towards one; Cloez et al.,
§4.1, Proposition 4.1, https://doi.org/10.1051/proc/201760225. -/
theorem thinPoissonImmigration_fixed_iff (p : I) (a r : ℝ≥0) (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hp : (p : ℝ) < 1) (hr : unitInterval.toNNReal p * r + a = r) :
    thinPoissonImmigration p a μ = μ ↔ μ = poissonMeasure r := by
  refine ⟨fun h => ?_, fun h => by rw [h, thinPoissonImmigration_poissonMeasure, hr]⟩
  have hr' := congrArg ((↑) : ℝ≥0 → ℝ) hr
  simp only [NNReal.coe_add, NNReal.coe_mul, unitInterval.coe_toNNReal] at hr'
  let F (u : ℝ) := pgf id μ (1 - u) * exp (r * u)
  have hF (u : ℝ) (hu : u ∈ Icc 0 1) : F u = F (p * u) := by
    have hg := pgf_thinPoissonImmigration p a μ hu
    rw [h] at hg
    simp only [F, hg, mul_assoc, ← exp_add]
    congr 2
    linear_combination -u * hr'
  have hc : ContinuousOn F (Icc 0 1) := by
    apply ContinuousOn.mul _ (by fun_prop)
    apply continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
    · exact fun _ _ => measurable_from_nat.aestronglyMeasurable
    · intro u hu
      apply ae_of_all
      intro n
      change ‖((1 - u) ^ n : ℝ)‖ ≤ (1 : ℝ)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg (1 - u)) (abs_one_sub_le hu)
    · exact integrable_const _
    · exact ae_of_all _ fun n => by fun_prop
  apply measure_eq_of_pgf
  intro u hu
  have hi (n : ℕ) : (p : ℝ) ^ n * u ∈ Icc 0 1 :=
    mul_mem ⟨pow_nonneg p.2.1 _, pow_le_one₀ p.2.1 p.2.2⟩ hu
  have he (n : ℕ) : F ((p : ℝ) ^ n * u) = F u := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, ← hF _ (hi n), ih]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one p.2.1 hp).mul_const u
  rw [zero_mul] at ht
  have hl := (hc 0 (show (0 : ℝ) ∈ Icc 0 1 by simp)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hi⟩)
  have hl' : Tendsto (fun _ : ℕ => F u) atTop (𝓝 (F 0)) := hl.congr (fun n => he n)
  have hf := tendsto_nhds_unique tendsto_const_nhds hl'
  simp only [F, mul_zero, exp_zero, mul_one, sub_zero, pgf_one] at hf
  rw [poisson_pgf, Real.exp_neg]
  apply (eq_div_iff (Real.exp_ne_zero _)).2 at hf
  simpa using hf

open MathlibExt.Analysis.SpecificLimits.PowerSeriesCoeffEqOfAgreeOnReciprocalsWanted in
/-- In the constant-rate immigration–death transition from a deterministic count `m`, binomial
survival and independent Poisson immigration give exactly the transition weights solving the
forward equations. Here `κ,γ,t ≥ 0`, the retention probability is `p = exp(-γt)`, and the
immigrant mean is `a = (κ/γ)(1-p)`. At `γ = 0` the equality concerns the totalized weights
(`κ/0 = 0`); the immigration–death interpretation uses `γ > 0`.

Sources: derived here from the generating function of the immigration–death transition weights;
Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
theorem thinPoissonImmigration_dirac_real_singleton (κ γ t : ℝ≥0) (m n : ℕ) (p : I) (a : ℝ≥0)
    (hp : (p : ℝ) = exp (-(γ * t : ℝ))) (ha : (a : ℝ) = κ / (γ : ℝ) * (1 - (p : ℝ))) :
    (thinPoissonImmigration p a (Measure.dirac m)).real {n} = immigrationDeathLaw κ γ m t n := by
  let μ := thinPoissonImmigration p a (Measure.dirac m)
  have hw (x : ℝ) : HasSum (fun j => immigrationDeathLaw κ γ m t j * x ^ j)
      ((1 + (x - 1) * exp (-(γ * t : ℝ))) ^ m *
        exp (κ / (γ : ℝ) * (x - 1) * (1 - exp (-(γ * t : ℝ))))) := by
    rw [← Complex.hasSum_ofReal]
    convert hasSum_immigrationDeathLaw_mul_pow κ γ m t x using 1
    · funext j; push_cast; ring
    · push_cast; ring
  refine coeff_eq_of_tsum_eq_on_inv_nat_add_two
    (fun j => μ.real {j}) (immigrationDeathLaw κ γ m t) (summable_mass_pow μ)
    (fun x _ => (hw x).summable) ?_ n
  intro j
  let x : ℝ := 1 / (j + 2)
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [x]; positivity, by
    dsimp [x]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]⟩
  have hG := pgf_thinPoissonImmigration p a (Measure.dirac m)
    (u := 1 - x) ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩
  rw [sub_sub_cancel] at hG
  change (∑' k, μ.real {k} * x ^ k) = _
  have hi := integrable_pow_of_abs_le_one (μ := μ) measurable_id
    ((abs_of_nonneg hx.1).trans_le hx.2)
  have he : pgf id μ x = ∑' k, μ.real {k} * x ^ k := integral_countable hi
  rw [← he, (hw x).tsum_eq]
  change pgf id (thinPoissonImmigration p a (Measure.dirac m)) x = _
  rw [hG, pgf, integral_dirac (by fun_prop)]
  simp only [id_eq, ha, hp]
  congr 2 <;> ring

end ProbabilityTheory
