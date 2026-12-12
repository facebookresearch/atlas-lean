/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stationary cumulants under pure pleiotropy

The definitions `WantedExt.Biology.StationaryCumulantsWanted.jointMGF`,
`WantedExt.Biology.StationaryCumulantsWanted.mixedDerivativeAtZero`,
`WantedExt.Biology.StationaryCumulantsWanted.mutationMGFTerm`,
`WantedExt.Biology.StationaryCumulantsWanted.mutationKernel`, and
`WantedExt.Biology.StationaryCumulantsWanted.HasCumulantInterchanges` describe joint
exponential moments, mixed derivatives, mutation-age contributions, and their interchanges.

## Main results

`WantedExt.Biology.StationaryCumulantsWanted.stationary_cumulants_pure_pleiotropy`
constructs the stationary law from the isogenic selection-mutation recurrence on an open,
shift-closed exponential-integrability domain containing zero, for a nonnegative Poisson mean,
probability population laws supported on nonnegative negative log-fitness, a probability mutation
law with strictly positive negative log-fitness, and summable age contributions. The proof uses
finite-generation identities, tightness, weak compactness, and bounded exponential truncations.
The cumulant identity additionally assumes a nonzero mixed order, integrability of its
persistence-weighted moment, and the specified differentiation and integral interchanges.

Source: T. Johnson and N. Barton, "Theoretical models of selection and mutation on
quantitative traits", Philosophical Transactions of the Royal Society B 360 (2005),
1411–1425, Appendix A(a), equations A1–A11,
https://doi.org/10.1098/rstb.2005.1667.
-/

@[expose] public section

namespace WantedExt.Biology.StationaryCumulantsWanted

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal Topology

/-- The joint MGF of negative log-fitness and trait, using Mathlib's MGF
of the linear projection `(x, z) ↦ u * x + v * z` at parameter one. -/
noncomputable def jointMGF (m : Measure (ℝ × ℝ)) (u v : ℝ) : ℝ :=
  mgf (fun p => u * p.1 + v * p.2) m 1

/-- The mixed derivative `∂ᵤᵃ ∂ᵥᵇ g(0, 0)`, including either zero order. -/
noncomputable def mixedDerivativeAtZero (g : ℝ → ℝ → ℝ) (a b : ℕ) : ℝ :=
  iteratedDeriv a (fun u => iteratedDeriv b (g u) 0) 0

/-- The age-`i` term M_m(u − i, v) − M_m(−i, 0), where M_m is the joint MGF of the mutation law m
(the contribution of mutations of age i to the stationary log-MGF, before multiplying by the
Poisson mutation mean). -/
noncomputable def mutationMGFTerm (m : Measure (ℝ × ℝ)) (i : ℕ) (u v : ℝ) : ℝ :=
  jointMGF m (u - (i : ℝ)) v - jointMGF m (-(i : ℝ)) 0

/-- The function (x, z) ↦ exp(−i x)(exp(u x + v z) − 1) of a mutation effect, the integrand of
the age-i term in equation A7 of Johnson and Barton (2005). -/
noncomputable def mutationKernel (i : ℕ) (p : ℝ × ℝ) (u v : ℝ) : ℝ :=
  Real.exp (-(i : ℝ) * p.1) * (Real.exp (u * p.1 + v * p.2) - 1)

/-- Explicit regularity for the mixed order `(a, b)`: differentiation commutes
with the age sum and each mutation integral, and the differentiated kernels are
integrable with summable integrals of their norms. The last two conditions justify
interchanging the age sum and mutation integral via `MeasureTheory.integral_tsum`. -/
def HasCumulantInterchanges (m : Measure (ℝ × ℝ)) (a b : ℕ) : Prop :=
  mixedDerivativeAtZero (fun u v => ∑' i : ℕ, mutationMGFTerm m i u v) a b =
    ∑' i : ℕ, mixedDerivativeAtZero (mutationMGFTerm m i) a b ∧
  (∀ i : ℕ, mixedDerivativeAtZero (mutationMGFTerm m i) a b =
    ∫ p, mixedDerivativeAtZero (mutationKernel i p) a b ∂m) ∧
  (∀ i : ℕ, Integrable (fun p => mixedDerivativeAtZero (mutationKernel i p) a b) m) ∧
  Summable (fun i : ℕ => ∫ p, ‖mixedDerivativeAtZero (mutationKernel i p) a b‖ ∂m)

private theorem exp_sub_one_derivative (n : ℕ) (hn : 0 < n) (c d : ℝ) :
    iteratedDeriv n (fun t => Real.exp (c + t * d) - 1) 0 = Real.exp c * d ^ n := by
  have hfun : (fun t => Real.exp (c + t * d) - 1) =
      (fun t => -1 + Real.exp c * Real.exp (d * t)) := by
    funext t
    rw [Real.exp_add, mul_comm t d]
    ring
  rw [hfun, iteratedDeriv_const_add hn, iteratedDeriv_const_mul_field]
  simp [iteratedDeriv_exp_const_mul]

private theorem kernel_derivative (i : ℕ) (p : ℝ × ℝ) (a b : ℕ)
    (hab : (a, b) ≠ (0, 0)) :
    mixedDerivativeAtZero (mutationKernel i p) a b =
      Real.exp (-(i : ℝ) * p.1) * p.1 ^ a * p.2 ^ b := by
  by_cases hb : b = 0
  · subst b
    have ha : 0 < a := Nat.pos_of_ne_zero fun ha => hab (by simp [ha])
    simp only [mixedDerivativeAtZero, iteratedDeriv_zero, mutationKernel, zero_mul,
      add_zero, pow_zero, mul_one]
    rw [iteratedDeriv_const_mul_field]
    have h := exp_sub_one_derivative a ha 0 p.1
    simpa using congrArg (Real.exp (-(i : ℝ) * p.1) * ·) h
  · have hbpos := Nat.pos_of_ne_zero hb
    have hv : (fun u => iteratedDeriv b (mutationKernel i p u) 0) =
        (fun u => (Real.exp (-(i : ℝ) * p.1) * p.2 ^ b) * Real.exp (p.1 * u)) := by
      funext u
      change iteratedDeriv b (fun v => Real.exp (-(i : ℝ) * p.1) *
        (Real.exp (u * p.1 + v * p.2) - 1)) 0 = _
      rw [iteratedDeriv_const_mul_field, exp_sub_one_derivative b hbpos]
      rw [mul_comm p.1 u]
      ring
    rw [mixedDerivativeAtZero, hv, iteratedDeriv_const_mul_field]
    simp only [iteratedDeriv_exp_const_mul, mul_zero, Real.exp_zero, mul_one]
    ring

private theorem persistence_series (x : ℝ) (hx : 0 < x) :
    ∑' i : ℕ, Real.exp (-(i : ℝ) * x) = 1 / (1 - Real.exp (-x)) := by
  have hlt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have heq : (fun i : ℕ => Real.exp (-(i : ℝ) * x)) =
      (fun i => Real.exp (-x) ^ i) := by
    funext i
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq]
  simpa only [one_div] using (hasSum_geometric_of_lt_one (Real.exp_pos (-x)).le hlt).tsum_eq

private theorem cumulant_series (m : Measure (ℝ × ℝ))
    (hpos : ∀ᵐ p ∂m, 0 < p.1) (a b : ℕ) (hab : (a, b) ≠ (0, 0))
    (hreg : HasCumulantInterchanges m a b) :
    mixedDerivativeAtZero (fun u v => ∑' i : ℕ, mutationMGFTerm m i u v) a b =
      ∫ p, p.1 ^ a * p.2 ^ b / (1 - Real.exp (-p.1)) ∂m := by
  rw [hreg.1]
  simp_rw [hreg.2.1]
  rw [integral_tsum_of_summable_integral_norm hreg.2.2.1 hreg.2.2.2]
  apply integral_congr_ae
  filter_upwards [hpos] with p hp
  have hk := fun i => kernel_derivative i p a b hab
  simp_rw [hk]
  rw [tsum_mul_right, tsum_mul_right, persistence_series p.1 hp]
  simp only [div_eq_mul_inv, one_mul]
  ring

private theorem age_step (m : Measure (ℝ × ℝ)) (i : ℕ) (u v : ℝ) :
    mutationMGFTerm m i (u - 1) v - mutationMGFTerm m i (-1) 0 =
      mutationMGFTerm m (i + 1) u v := by
  have hu : u - 1 - (i : ℝ) = u - ((i + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  have hz : -1 - (i : ℝ) = -((i + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  simp only [mutationMGFTerm, hu, hz]
  ring

private theorem age_sum_step (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m]
    (n : ℕ) (u v : ℝ) :
    (∑ i ∈ Finset.range n, mutationMGFTerm m i (u - 1) v) -
        (∑ i ∈ Finset.range n, mutationMGFTerm m i (-1) 0) +
        (jointMGF m u v - 1) =
      ∑ i ∈ Finset.range (n + 1), mutationMGFTerm m i u v := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [age_step]
  rw [Finset.sum_range_succ']
  simp [mutationMGFTerm, jointMGF, mgf]

private theorem finite_mgf (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m]
    (ν : ℝ≥0) (f : ℕ → Measure (ℝ × ℝ))
    (hisogenic : f 0 = Measure.dirac (0, 0)) (D : Set (ℝ × ℝ))
    (hDzero : (0, 0) ∈ D) (hDshift : ∀ p ∈ D, (p.1 - 1, p.2) ∈ D)
    (hevolution : ∀ (τ : ℕ) (p : ℝ × ℝ), p ∈ D →
      jointMGF (f (τ + 1)) p.1 p.2 =
        jointMGF (f τ) (p.1 - 1) p.2 / jointMGF (f τ) (-1) 0 *
          Real.exp ((ν : ℝ) * (jointMGF m p.1 p.2 - 1)))
    (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ D) :
    jointMGF (f n) p.1 p.2 =
      Real.exp ((ν : ℝ) * ∑ i ∈ Finset.range n, mutationMGFTerm m i p.1 p.2) := by
  induction n generalizing p with
  | zero => simp [hisogenic, jointMGF, mgf]
  | succ n ih =>
    rw [hevolution n p hp, ih (p.1 - 1, p.2) (hDshift p hp),
      ih (-1, 0) (by simpa using hDshift (0, 0) hDzero)]
    rw [← Real.exp_sub, ← Real.exp_add, ← mul_sub, ← mul_add, age_sum_step]

private theorem population_mgf_limit (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m]
    (ν : ℝ≥0) (f : ℕ → Measure (ℝ × ℝ))
    (hisogenic : f 0 = Measure.dirac (0, 0)) (D : Set (ℝ × ℝ))
    (hDzero : (0, 0) ∈ D) (hDshift : ∀ p ∈ D, (p.1 - 1, p.2) ∈ D)
    (hevolution : ∀ (τ : ℕ) (p : ℝ × ℝ), p ∈ D →
      jointMGF (f (τ + 1)) p.1 p.2 =
        jointMGF (f τ) (p.1 - 1) p.2 / jointMGF (f τ) (-1) 0 *
          Real.exp ((ν : ℝ) * (jointMGF m p.1 p.2 - 1)))
    (hsummable : ∀ p ∈ D, Summable (fun i : ℕ => mutationMGFTerm m i p.1 p.2))
    (p : ℝ × ℝ) (hp : p ∈ D) :
    Tendsto (fun n : ℕ => jointMGF (f n) p.1 p.2) atTop
      (𝓝 (Real.exp ((ν : ℝ) * ∑' i : ℕ, mutationMGFTerm m i p.1 p.2))) := by
  simp_rw [finite_mgf m ν f hisogenic D hDzero hDshift hevolution _ p hp]
  exact Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul (hsummable p hp).tendsto_sum_tsum_nat)

private theorem stationary_cumulant (m : Measure (ℝ × ℝ)) (ν : ℝ≥0)
    (μ : Measure (ℝ × ℝ)) (D : Set (ℝ × ℝ)) (hDopen : IsOpen D)
    (hDzero : (0, 0) ∈ D) (hpos : ∀ᵐ p ∂m, 0 < p.1)
    (hmgf : ∀ p ∈ D, jointMGF μ p.1 p.2 =
      Real.exp ((ν : ℝ) * ∑' i : ℕ, mutationMGFTerm m i p.1 p.2))
    (a b : ℕ) (hab : (a, b) ≠ (0, 0)) (hreg : HasCumulantInterchanges m a b) :
    mixedDerivativeAtZero (fun u v => cgf (fun p => u * p.1 + v * p.2) μ 1) a b =
      (ν : ℝ) * ∫ p, p.1 ^ a * p.2 ^ b / (1 - Real.exp (-p.1)) ∂m := by
  have heq : mixedDerivativeAtZero
      (fun u v => cgf (fun p => u * p.1 + v * p.2) μ 1) a b =
      mixedDerivativeAtZero (fun u v => (ν : ℝ) *
        ∑' i : ℕ, mutationMGFTerm m i u v) a b := by
    apply Filter.EventuallyEq.iteratedDeriv_eq a
    have hu : Tendsto (fun u : ℝ => (u, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) := by
      exact (by fun_prop : Continuous fun u : ℝ => (u, (0 : ℝ))).tendsto 0
    filter_upwards [hu (hDopen.mem_nhds hDzero)] with u hu
    apply Filter.EventuallyEq.iteratedDeriv_eq b
    have hv : Tendsto (fun v : ℝ => (u, v)) (𝓝 0) (𝓝 (u, 0)) := by
      exact (by fun_prop : Continuous fun v : ℝ => (u, v)).tendsto 0
    filter_upwards [hv (hDopen.mem_nhds hu)] with v hv
    change Real.log (jointMGF μ u v) = _
    rw [hmgf (u, v) hv, Real.log_exp]
  rw [heq]
  simp only [mixedDerivativeAtZero, iteratedDeriv_const_mul_field]
  rw [← mixedDerivativeAtZero, cumulant_series m hpos a b hab hreg]

private theorem uniform_first_moment (f : ℕ → Measure (ℝ × ℝ))
    (hprob : ∀ n, IsProbabilityMeasure (f n))
    (hnonneg : ∀ n, ∀ᵐ p ∂f n, 0 ≤ p.1)
    (D : Set (ℝ × ℝ)) (hDopen : IsOpen D) (hDzero : (0, 0) ∈ D)
    (hint : ∀ n p, p ∈ D → Integrable
      (fun q => Real.exp (p.1 * q.1 + p.2 * q.2)) (f n))
    (L : ℝ × ℝ → ℝ)
    (hlim : ∀ p ∈ D, Tendsto (fun n => jointMGF (f n) p.1 p.2) atTop (𝓝 (L p))) :
    ∃ C : ℝ, ∀ n, Integrable (fun q => ‖q‖) (f n) ∧ (∫ q, ‖q‖ ∂f n) ≤ C := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hDopen (0, 0) hDzero
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hp : (δ, δ) ∈ D := by
    apply hball
    simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs,
      abs_of_pos hδ, δ, abs_of_pos hε] using half_lt_self hε
  have hm : (δ, -δ) ∈ D := by
    apply hball
    simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs,
      abs_of_pos hδ, δ, abs_of_pos hε] using half_lt_self hε
  have ht : Tendsto (fun n => (jointMGF (f n) δ δ + jointMGF (f n) δ (-δ)) / δ)
      atTop (𝓝 ((L (δ, δ) + L (δ, -δ)) / δ)) :=
    ((hlim (δ, δ) hp).add (hlim (δ, -δ) hm)).div_const δ
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).bddAbove
  refine ⟨C, fun n => ?_⟩
  let _ : IsProbabilityMeasure (f n) := hprob n
  have hbound : ∀ᵐ q ∂f n, ‖q‖ ≤
      (Real.exp (δ * q.1 + δ * q.2) + Real.exp (δ * q.1 + -δ * q.2)) / δ := by
    filter_upwards [hnonneg n] with q hq
    have hn : ‖q‖ ≤ q.1 + |q.2| := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left hq)
    have he := Real.add_one_le_exp (δ * (q.1 + |q.2|))
    apply (le_div_iff₀ hδ).mpr
    rcases le_or_gt 0 q.2 with hz | hz
    · rw [abs_of_nonneg hz] at he hn
      have hp0 := Real.exp_pos (δ * q.1 + -δ * q.2)
      rw [mul_add] at he
      nlinarith
    · rw [abs_of_neg hz] at he hn
      have hp0 := Real.exp_pos (δ * q.1 + δ * q.2)
      have he' : δ * (q.1 + -q.2) = δ * q.1 + -δ * q.2 := by ring
      rw [he'] at he
      nlinarith
  have hi := ((hint n (δ, δ) hp).add (hint n (δ, -δ) hm)).div_const δ
  have hiNorm : Integrable (fun q => ‖q‖) (f n) :=
    hi.mono' (by fun_prop) (by
      filter_upwards [hbound] with q hq
      simpa only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg q)] using hq)
  refine ⟨hiNorm, ?_⟩
  calc
    (∫ q, ‖q‖ ∂f n) ≤ ∫ q,
        (Real.exp (δ * q.1 + δ * q.2) + Real.exp (δ * q.1 + -δ * q.2)) / δ ∂f n :=
      integral_mono_ae hiNorm hi hbound
    _ = (jointMGF (f n) δ δ + jointMGF (f n) δ (-δ)) / δ := by
      rw [integral_div, integral_add (hint n (δ, δ) hp) (hint n (δ, -δ) hm)]
      simp only [jointMGF, mgf, one_mul]
    _ ≤ C := hC (Set.mem_range_self n)

private theorem tight_of_uniform_first_moment (f : ℕ → Measure (ℝ × ℝ))
    (hprob : ∀ n, IsProbabilityMeasure (f n)) (C : ℝ)
    (hint : ∀ n, Integrable (fun q => ‖q‖) (f n))
    (hbound : ∀ n, (∫ q, ‖q‖ ∂f n) ≤ C) : IsTightMeasureSet (Set.range f) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases htop : ε = ⊤
  · subst ε
    exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
  let R := (|C| + 1) / ε.toReal
  have hR : 0 < R := div_pos (by positivity) he
  refine ⟨Metric.closedBall (0 : ℝ × ℝ) R, isCompact_closedBall _ _, ?_⟩
  rintro μ ⟨n, rfl⟩
  let _ : IsProbabilityMeasure (f n) := hprob n
  have hmark := (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun q => norm_nonneg q) (hint n) R).trans (hbound n)
  have hreal : (f n).real {q | R ≤ ‖q‖} ≤ ε.toReal := by
    apply (mul_le_mul_iff_right₀ hR).mp
    calc
      R * (f n).real {q | R ≤ ‖q‖} ≤ C := hmark
      _ ≤ R * ε.toReal := by
        dsimp [R]
        rw [div_mul_cancel₀ _ he.ne']
        exact (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  have hmeasure : f n {q | R ≤ ‖q‖} ≤ ε :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp hreal
  refine (measure_mono ?_).trans hmeasure
  intro q hq
  have : R < ‖q‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq
  exact this.le

private theorem weak_mgf_lower (μn : ℕ → ProbabilityMeasure (ℝ × ℝ))
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hweak : Tendsto μn atTop (𝓝 μ))
    (p : ℝ × ℝ) (ℓ : ℝ)
    (hint : ∀ n, Integrable (fun q => Real.exp (p.1 * q.1 + p.2 * q.2)) (μn n : Measure (ℝ × ℝ)))
    (hlim : Tendsto (fun n => jointMGF (μn n : Measure (ℝ × ℝ)) p.1 p.2) atTop (𝓝 ℓ)) :
    Integrable (fun q => Real.exp (p.1 * q.1 + p.2 * q.2)) (μ : Measure (ℝ × ℝ)) ∧
      jointMGF (μ : Measure (ℝ × ℝ)) p.1 p.2 ≤ ℓ := by
  have hnonneg : ∀ q : ℝ × ℝ, 0 ≤ Real.exp (p.1 * q.1 + p.2 * q.2) :=
    fun q => (Real.exp_pos _).le
  have hle := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (μ : Measure (ℝ × ℝ))) (μs := fun n => (μn n : Measure (ℝ × ℝ)))
    (by fun_prop : Continuous fun q : ℝ × ℝ => Real.exp (p.1 * q.1 + p.2 * q.2))
    hnonneg (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hG)
  have hn : ∀ n, (∫⁻ q, ENNReal.ofReal (Real.exp (p.1 * q.1 + p.2 * q.2))
      ∂(μn n : Measure (ℝ × ℝ))) = ENNReal.ofReal (jointMGF (μn n : Measure (ℝ × ℝ)) p.1 p.2) := by
    intro n
    simpa only [jointMGF, mgf, one_mul] using
      (ofReal_integral_eq_lintegral_ofReal (hint n) (.of_forall hnonneg)).symm
  simp_rw [hn] at hle
  have hl : Tendsto (fun n => ENNReal.ofReal (jointMGF (μn n : Measure (ℝ × ℝ)) p.1 p.2))
      atTop (𝓝 (ENNReal.ofReal ℓ)) := by
    simpa only [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto ℓ).comp hlim
  rw [hl.liminf_eq] at hle
  have hi : Integrable (fun q => Real.exp (p.1 * q.1 + p.2 * q.2)) (μ : Measure (ℝ × ℝ)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg (hnonneg _)] using
      hle.trans_lt (ENNReal.ofReal_lt_top)
  have hℓ : 0 ≤ ℓ := ge_of_tendsto hlim (.of_forall fun n => by
    simp only [jointMGF, mgf, one_mul]
    exact integral_nonneg hnonneg)
  refine ⟨hi, ?_⟩
  have hμ := ofReal_integral_eq_lintegral_ofReal hi (.of_forall hnonneg)
  rw [← hμ] at hle
  simpa only [jointMGF, mgf, one_mul] using (ENNReal.ofReal_le_ofReal_iff hℓ).mp hle

private theorem exponential_cutoff_bound (c R t : ℝ) (hc : 1 < c) :
    Real.exp t ≤ min (Real.exp t) (Real.exp R) +
      Real.exp (-(c - 1) * R) * Real.exp (c * t) := by
  by_cases ht : t ≤ R
  · rw [min_eq_left (Real.exp_le_exp.mpr ht)]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right (Real.exp_le_exp.mpr (not_le.mp ht).le)]
    have h : t ≤ -(c - 1) * R + c * t := by nlinarith
    have he := Real.exp_le_exp.mpr h
    rw [Real.exp_add] at he
    exact he.trans (le_add_of_nonneg_left (Real.exp_pos R).le)

private theorem weak_mgf_eq (μn : ℕ → ProbabilityMeasure (ℝ × ℝ))
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hweak : Tendsto μn atTop (𝓝 μ))
    (p : ℝ × ℝ) (c ℓ ℓc : ℝ) (hc : 1 < c)
    (hint : ∀ n, Integrable (fun q => Real.exp (p.1 * q.1 + p.2 * q.2)) (μn n : Measure (ℝ × ℝ)))
    (hintc : ∀ n, Integrable (fun q => Real.exp ((c * p.1) * q.1 +
      (c * p.2) * q.2)) (μn n : Measure (ℝ × ℝ)))
    (hlim : Tendsto (fun n => jointMGF (μn n : Measure (ℝ × ℝ)) p.1 p.2) atTop (𝓝 ℓ))
    (hlimc : Tendsto (fun n => jointMGF (μn n : Measure (ℝ × ℝ)) (c * p.1) (c * p.2))
      atTop (𝓝 ℓc)) :
    Integrable (fun q => Real.exp (p.1 * q.1 + p.2 * q.2)) (μ : Measure (ℝ × ℝ)) ∧
      jointMGF (μ : Measure (ℝ × ℝ)) p.1 p.2 = ℓ := by
  obtain ⟨hi, hlo⟩ := weak_mgf_lower μn μ hweak p ℓ hint hlim
  refine ⟨hi, le_antisymm hlo ?_⟩
  have hupper : ∀ R : ℝ, ℓ ≤ jointMGF (μ : Measure (ℝ × ℝ)) p.1 p.2 +
      Real.exp (-(c - 1) * R) * ℓc := by
    intro R
    let g : BoundedContinuousFunction (ℝ × ℝ) ℝ :=
      { toFun := fun q => min (Real.exp (p.1 * q.1 + p.2 * q.2)) (Real.exp R)
        continuous_toFun := by fun_prop
        map_bounded' := by
          refine ⟨Real.exp R, fun x y => ?_⟩
          rw [Real.dist_eq]
          apply abs_le.mpr
          have hx : 0 ≤ min (Real.exp (p.1 * x.1 + p.2 * x.2)) (Real.exp R) := by positivity
          have hy : 0 ≤ min (Real.exp (p.1 * y.1 + p.2 * y.2)) (Real.exp R) := by positivity
          have hx' := min_le_right (Real.exp (p.1 * x.1 + p.2 * x.2)) (Real.exp R)
          have hy' := min_le_right (Real.exp (p.1 * y.1 + p.2 * y.2)) (Real.exp R)
          constructor <;> linarith }
    have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak g
    have hseq : ∀ n, jointMGF (μn n : Measure (ℝ × ℝ)) p.1 p.2 ≤
        (∫ q, g q ∂(μn n : Measure (ℝ × ℝ))) +
          Real.exp (-(c - 1) * R) * jointMGF (μn n : Measure (ℝ × ℝ)) (c * p.1) (c * p.2) := by
      intro n
      have hgint : Integrable g (μn n : Measure (ℝ × ℝ)) := g.integrable _
      have hb : ∀ q : ℝ × ℝ, Real.exp (p.1 * q.1 + p.2 * q.2) ≤
          g q + Real.exp (-(c - 1) * R) *
            Real.exp ((c * p.1) * q.1 + (c * p.2) * q.2) := by
        intro q
        have heq : c * (p.1 * q.1 + p.2 * q.2) =
            (c * p.1) * q.1 + (c * p.2) * q.2 := by ring
        simpa [g, heq] using exponential_cutoff_bound c R (p.1 * q.1 + p.2 * q.2) hc
      have h := integral_mono (hint n) (hgint.add ((hintc n).const_mul _)) hb
      change (∫ q, Real.exp (p.1 * q.1 + p.2 * q.2) ∂(μn n : Measure (ℝ × ℝ))) ≤
        ∫ q, g q + Real.exp (-(c - 1) * R) *
          Real.exp ((c * p.1) * q.1 + (c * p.2) * q.2) ∂(μn n : Measure (ℝ × ℝ)) at h
      rw [integral_add hgint ((hintc n).const_mul _), integral_const_mul] at h
      simpa only [jointMGF, mgf, one_mul] using h
    have hle := le_of_tendsto_of_tendsto hlim
      (hg.add (tendsto_const_nhds.mul hlimc)) (.of_forall hseq)
    have hgμ : Integrable g (μ : Measure (ℝ × ℝ)) := g.integrable _
    have hgm : (∫ q, g q ∂(μ : Measure (ℝ × ℝ))) ≤ jointMGF (μ : Measure (ℝ × ℝ)) p.1 p.2 := by
      simp only [jointMGF, mgf, one_mul]
      apply integral_mono hgμ hi
      intro q
      exact min_le_left _ _
    exact hle.trans (add_le_add hgm le_rfl)
  have hdecay : Tendsto (fun R : ℝ => Real.exp (-(c - 1) * R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by linarith : -(c - 1) < 0)).mpr tendsto_id)
  have hfinal := ge_of_tendsto
    (tendsto_const_nhds.add (hdecay.mul_const ℓc)) (.of_forall hupper)
  simpa using hfinal

/-- **Stationary MGF and mixed cumulants under pure pleiotropy.**
An infinite population has haplotype law `f τ` after `τ` generations, initially
concentrated at `(0, 0)`. Every population law is supported on nonnegative negative
log-fitness. Negative log-fitness and the neutral trait are additive.
Mutation effects have probability law `m`, with strictly positive negative log-fitness.
The nonnegative Poisson mean `ν` represents `n * μ`. The MGF recurrence expresses
selection reweighting by `exp(-x)`, followed by addition of independent effects with
an independent Poisson mutation count; the selection factor does not depend on the trait.

On an open MGF domain `D` containing the origin and closed under `u ↦ u - 1`,
assume exponential integrability for the mutation and population laws and summability
of the age contributions. These make explicit the finiteness required for the page's
stationary MGF, without asserting convergence where it diverges. There is a limiting
probability law `fLimit`, supported on nonnegative negative log-fitness, with
`M_fLimit(u,v) = exp(ν * ∑ᵢ (M_m(u-i,v) - M_m(-i,0)))`, and the population MGFs
converge to it on `D`.

For every natural mixed order `(a, b) ≠ (0, 0)`, when the persistence-weighted moment
is integrable and `HasCumulantInterchanges m a b` holds, the actual mixed derivative
of the stationary CGF is `ν * E_m[X^a * Z^b / (1 - exp(-X))]`.
Thus all such cumulants are mutation moments weighted by persistence `1/S`.

Source: T. Johnson and N. Barton, "Theoretical models of selection and mutation on
quantitative traits", Philosophical Transactions of the Royal Society B 360 (2005),
1411–1425, Appendix A(a), equations A1–A11,
https://doi.org/10.1098/rstb.2005.1667. -/
public theorem stationary_cumulants_pure_pleiotropy
    (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m]
    (ν : ℝ≥0) (f : ℕ → Measure (ℝ × ℝ))
    (hprob : ∀ τ : ℕ, IsProbabilityMeasure (f τ))
    (hmutation_pos : ∀ᵐ p ∂m, 0 < p.1)
    (hpopulation_nonneg : ∀ τ : ℕ, ∀ᵐ p ∂f τ, 0 ≤ p.1)
    (hisogenic : f 0 = Measure.dirac (0, 0))
    (D : Set (ℝ × ℝ)) (hDopen : IsOpen D) (hDzero : (0, 0) ∈ D)
    (hDshift : ∀ p ∈ D, (p.1 - 1, p.2) ∈ D)
    (hmutation_integrable : ∀ p ∈ D,
      Integrable (fun q => Real.exp (p.1 * q.1 + p.2 * q.2)) m)
    (hpopulation_integrable : ∀ (τ : ℕ) (p : ℝ × ℝ), p ∈ D →
      Integrable (fun q => Real.exp (p.1 * q.1 + p.2 * q.2)) (f τ))
    (hevolution : ∀ (τ : ℕ) (p : ℝ × ℝ), p ∈ D →
      jointMGF (f (τ + 1)) p.1 p.2 =
        jointMGF (f τ) (p.1 - 1) p.2 / jointMGF (f τ) (-1) 0 *
          Real.exp ((ν : ℝ) * (jointMGF m p.1 p.2 - 1)))
    (hsummable : ∀ p ∈ D, Summable (fun i : ℕ => mutationMGFTerm m i p.1 p.2)) :
    ∃ fLimit : Measure (ℝ × ℝ), IsProbabilityMeasure fLimit ∧
      (∀ᵐ p ∂fLimit, 0 ≤ p.1) ∧
      (∀ p ∈ D, Integrable (fun q => Real.exp (p.1 * q.1 + p.2 * q.2)) fLimit) ∧
      (∀ p ∈ D,
        jointMGF fLimit p.1 p.2 =
          Real.exp ((ν : ℝ) * ∑' i : ℕ, mutationMGFTerm m i p.1 p.2) ∧
        Tendsto (fun τ : ℕ => jointMGF (f τ) p.1 p.2) atTop
          (𝓝 (jointMGF fLimit p.1 p.2))) ∧
      (∀ a b : ℕ, (a, b) ≠ (0, 0) →
        Integrable (fun p => p.1 ^ a * p.2 ^ b / (1 - Real.exp (-p.1))) m →
        HasCumulantInterchanges m a b →
        mixedDerivativeAtZero
          (fun u v => cgf (fun p => u * p.1 + v * p.2) fLimit 1) a b =
          (ν : ℝ) * ∫ p, p.1 ^ a * p.2 ^ b / (1 - Real.exp (-p.1)) ∂m)
    := by
  obtain ⟨_, _⟩ := hmutation_integrable (0, 0) hDzero
  let L := fun p : ℝ × ℝ =>
    Real.exp ((ν : ℝ) * ∑' i : ℕ, mutationMGFTerm m i p.1 p.2)
  have hlim := population_mgf_limit m ν f hisogenic D hDzero hDshift hevolution hsummable
  obtain ⟨C, hC⟩ := uniform_first_moment f hprob hpopulation_nonneg D hDopen hDzero
    hpopulation_integrable L hlim
  have htight := tight_of_uniform_first_moment f hprob C (fun n => (hC n).1)
    (fun n => (hC n).2)
  let μn : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun n => ⟨f n, hprob n⟩
  have hset : {((μ : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) |
      μ ∈ Set.range μn} = Set.range f := by
    ext μ
    constructor
    · rintro ⟨μ', ⟨n, rfl⟩, rfl⟩
      exact Set.mem_range_self n
    · rintro ⟨n, rfl⟩
      exact ⟨μn n, Set.mem_range_self n, rfl⟩
  have hcompact : IsCompact (closure (Set.range μn)) :=
    isCompact_closure_of_isTightMeasureSet (hset.symm ▸ htight)
  obtain ⟨μ, _, φ, hφ, hweak⟩ :=
    hcompact.isSeqCompact (fun n => subset_closure (Set.mem_range_self n))
  have hsupport : ∀ᵐ p ∂(μ : Measure (ℝ × ℝ)), 0 ≤ p.1 := by
    have hG : ∀ n, (μn (φ n) : Measure (ℝ × ℝ)) {p | p.1 < 0} = 0 := by
      intro n
      simpa only [μn, ProbabilityMeasure.coe_mk, ae_iff, not_le] using hpopulation_nonneg (φ n)
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak
      (isOpen_lt continuous_fst continuous_const : IsOpen {p : ℝ × ℝ | p.1 < 0})
    simp_rw [Function.comp_def, hG] at hle
    have hzero : (μ : Measure (ℝ × ℝ)) {p | p.1 < 0} = 0 := by
      simpa using hle
    simpa only [ae_iff, not_le] using hzero
  have hdata : ∀ p ∈ D,
      Integrable (fun q => Real.exp (p.1 * q.1 + p.2 * q.2)) (μ : Measure (ℝ × ℝ)) ∧
        jointMGF (μ : Measure (ℝ × ℝ)) p.1 p.2 = L p := by
    intro p hp
    have hcont : Continuous (fun c : ℝ => (c * p.1, c * p.2)) := by fun_prop
    obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.mp (hDopen.preimage hcont) 1 (by simpa using hp)
    let c := 1 + ε / 2
    have hc : 1 < c := by dsimp [c]; linarith
    have hcD : (c * p.1, c * p.2) ∈ D := by
      apply hεD
      change dist c 1 < ε
      simpa [Real.dist_eq, c, abs_of_pos hε] using half_lt_self hε
    exact weak_mgf_eq (fun n => μn (φ n)) μ hweak p c (L p) (L (c * p.1, c * p.2)) hc
      (fun n => hpopulation_integrable (φ n) p hp)
      (fun n => hpopulation_integrable (φ n) (c * p.1, c * p.2) hcD)
      ((hlim p hp).comp hφ.tendsto_atTop)
      ((hlim (c * p.1, c * p.2) hcD).comp hφ.tendsto_atTop)
  refine ⟨μ, inferInstance, hsupport, fun p hp => (hdata p hp).1, ?_, ?_⟩
  · intro p hp
    refine ⟨(hdata p hp).2, ?_⟩
    rw [(hdata p hp).2]
    exact hlim p hp
  · intro a b hab _ hreg
    exact stationary_cumulant m ν μ D hDopen hDzero hmutation_pos
      (fun p hp => (hdata p hp).2) a b hab hreg

end WantedExt.Biology.StationaryCumulantsWanted
