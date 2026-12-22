/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.FellerDiffusion
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Real.Sqrt

/-!
# Poisson marking of a doomed Feller branching diffusion

The mass has drift `-a z` and infinitesimal variance `z`. Stopping at the first mark of
intensity `L z` adds a killing term `-L z f` to the generator. Test the resulting forward
equation against `exp (-u z)` and choose the nonnegative root of `u²/2 + a u = L`.
The tested expectation is then constant. At extinction its integrand is the indicator that
no mark has occurred. This argument does not replace the random total population time by its mean.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped NNReal

namespace MathlibExt.Probability.FellerBranchingDiffusion

/-- Weak forward model for a doomed, marked branching diffusion on a measure space with law `P`.
`Z t` is its nonnegative mass, `A t` the event of no mark by time `t`, `x` the initial mass,
`-a` the drift per unit mass, and `L` the mark intensity per unit mass. At nonnegative times the
mass and events are measurable, the events decrease from the whole space, the initial mass is
`x` almost surely, and almost every path eventually has zero mass at integer times. For every
`u ≥ 0` the derivative on `[0,∞)` of the unmarked expectation of `exp (-u Z)` equals the
unmarked expectation of `Z exp (-u Z)` times `u²/2 + a u - L`. This is the killed generator
`z f''/2 - a z f' - L z f` on exponentials, not a prescribed probability of a mark.
Sources: M. M. Osmond, S. P. Otto and G. Martin, Genetics 214 (2020), 493–510, Eq. (3),
https://doi.org/10.1534/genetics.119.302890; weak-generator formulation given here. -/
structure IsDoomedMarkedDiffusion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → Ω → ℝ≥0) (A : ℝ → Set Ω) (x a L : ℝ≥0) : Prop where
  /-- `Z t` is measurable at every nonnegative time.
Sources: Osmond, Otto and Martin (2020), Eq. (3), measurable-process convention. -/
  measurable_mass : ∀ t, 0 ≤ t → Measurable (Z t)
  /-- The event `A t` of no mark by `t` is measurable at every nonnegative time.
Sources: Osmond, Otto and Martin (2020), Eq. (3), measurable-event convention. -/
  measurable_unmarked : ∀ t, 0 ≤ t → MeasurableSet (A t)
  /-- The unmarked events decrease on the nonnegative time axis.
Sources: Osmond, Otto and Martin (2020), Eq. (3), first-mark interpretation. -/
  unmarked_antitone : AntitoneOn A (Ici 0)
  /-- At time zero no mark has occurred.
Sources: Osmond, Otto and Martin (2020), Eq. (3), initial condition. -/
  unmarked_zero : A 0 = univ
  /-- The initial mass is `x` almost surely under `P`.
Sources: Osmond, Otto and Martin (2020), Eq. (3) uses one initial copy. -/
  mass_zero : ∀ᵐ ω ∂P, Z 0 ω = x
  /-- Almost surely the mass is zero at all sufficiently large integer times.
Sources: Osmond, Otto and Martin (2020), Eq. (3), lineage fated for extinction. -/
  extinction : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Z n ω = 0
  /-- For every `u ≥ 0` and `t ≥ 0` the unmarked Laplace transform has derivative given
by the variance-one branching generator with drift `-a` and killing rate `L z`.
Sources: Osmond, Otto and Martin (2020), Eq. (3); weak forward equation formulated here. -/
  forward : ∀ u : ℝ, 0 ≤ u → ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt (fun s => ∫ ω in A s, exp (-(u * (Z s ω : ℝ))) ∂P)
      ((u ^ 2 / 2 + a * u - L) * ∫ ω in A t, (Z t ω : ℝ) * exp (-(u * (Z t ω : ℝ))) ∂P)
      (Ici 0) t

/-- In a probability space let `Z,A` satisfy the doomed marked branching diffusion's forward
equation and initial, measurability, monotonicity and almost-sure extinction conditions
(`IsDoomedMarkedDiffusion`), with initial mass `x ≥ 0`, decline `a ≥ 0` and mark rate `L ≥ 0`.
The probability of at least one mark is `1 - exp (-(√(a²+2L) - a) x)`. The complement of
remaining unmarked at every integer time detects a mark at any finite time.
Sources: M. M. Osmond, S. P. Otto and G. Martin, Genetics 214 (2020), Eq. (3),
https://doi.org/10.1534/genetics.119.302890; general initial mass and critical case derived here. -/
theorem IsDoomedMarkedDiffusion.prob_ever_marked {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ → Ω → ℝ≥0} {A : ℝ → Set Ω}
    {x a L : ℝ≥0} (h : IsDoomedMarkedDiffusion P Z A x a L) :
    P.real (⋂ n : ℕ, A n)ᶜ = 1 - exp (-((√((a : ℝ) ^ 2 + 2 * L) - a) * x)) := by
  let u := √((a : ℝ) ^ 2 + 2 * L) - a
  have hs := Real.sq_sqrt (show 0 ≤ (a : ℝ) ^ 2 + 2 * L by positivity)
  have hu : 0 ≤ u := by
    dsimp [u]
    have hh : (a : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 + 2 * (L : ℝ) :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) L.2)
    have := Real.sqrt_le_sqrt hh
    simpa [Real.sqrt_sq a.2] using sub_nonneg.mpr this
  have hroot : u ^ 2 / 2 + a * u - L = 0 := by dsimp [u]; nlinarith only [hs]
  let F (t : ℝ) := ∫ ω in A t, exp (-(u * (Z t ω : ℝ))) ∂P
  have hd (t : ℝ) (ht : t ∈ Ici 0) : HasDerivWithinAt F 0 (Ici 0) t := by
    simpa [F, hroot] using h.forward u hu t ht
  have hF0 : F 0 = exp (-(u * x)) := by
    simp only [F, h.unmarked_zero, Measure.restrict_univ]
    calc _ = ∫ _ : Ω, exp (-(u * x)) ∂P :=
            integral_congr_ae (h.mass_zero.mono fun ω hw => by rw [hw])
         _ = _ := by simp
  have hF (n : ℕ) : F n = exp (-(u * x)) := by
    rw [← hF0]
    apply constant_of_has_deriv_right_zero (a := 0) (b := (n : ℝ))
    · exact (fun t ht => (hd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
    · exact fun t ht => (hd t ht.1).mono (Ici_subset_Ici.2 ht.1)
    · exact ⟨Nat.cast_nonneg _, le_rfl⟩
  let S := ⋂ n : ℕ, A n
  have hS : MeasurableSet S := MeasurableSet.iInter fun n => h.measurable_unmarked n (by positivity)
  let g (n : ℕ) := (A n).indicator fun ω => exp (-(u * (Z n ω : ℝ)))
  have hg (n : ℕ) : AEStronglyMeasurable (g n) P := by
    have hz := h.measurable_mass n (by positivity)
    exact ((by fun_prop : Measurable (fun ω => exp (-(u * (Z n ω : ℝ))))).indicator
      (h.measurable_unmarked n (by positivity))).aestronglyMeasurable
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop (𝓝 (S.indicator 1 ω)) := by
    filter_upwards [h.extinction] with ω hω
    by_cases hw : ω ∈ S
    · apply tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with n hn
      simp [g, hw, mem_iInter.mp hw n, hn]
    · have hw' : ∃ j : ℕ, ω ∉ A j := by simpa [S] using hw
      obtain ⟨j, hj⟩ := hw'
      apply tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop j] with n hn
      have hn' : ω ∉ A n := fun ha => hj (h.unmarked_antitone (by positivity : 0 ≤ (j : ℝ))
        (by positivity : 0 ≤ (n : ℝ)) (by exact_mod_cast hn) ha)
      simp [g, hw, hn']
  have hbound (n : ℕ) : ∀ᵐ ω ∂P, ‖g n ω‖ ≤ (1 : ℝ) := by
    apply ae_of_all
    intro ω
    by_cases hw : ω ∈ A n
    · simpa [g, hw, Real.norm_eq_abs] using mul_nonneg hu (Z n ω).2
    · simp [g, hw]
  have hc := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ)) hg
    (integrable_const _) hbound hlim
  have heq (n : ℕ) : ∫ ω, g n ω ∂P = exp (-(u * x)) := by
    rw [show (∫ ω, g n ω ∂P) = F n from
      integral_indicator (h.measurable_unmarked n (by positivity))]
    exact hF n
  simp only [heq, integral_indicator_one hS] at hc
  have hprob : P.real S = exp (-(u * x)) := tendsto_nhds_unique hc tendsto_const_nhds
  change P.real Sᶜ = _
  rw [measureReal_compl hS, probReal_univ, hprob]

private theorem tendsto_exp_mul_nat_of_neg {m : ℝ} (hm : m < 0) :
    Tendsto (fun n : ℕ => exp (m * n)) atTop (𝓝 0) := by
  simpa only [mul_comm m, Real.exp_nat_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos m).le (exp_lt_one_iff.mpr hm))

private theorem tendsto_clusterMean {b : ℝ} (hb : 0 < b) (m : ℝ) :
    Tendsto (fun n : ℕ => clusterMean b m n) atTop (𝓝 (max m 0 / b)) := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have he := tendsto_exp_mul_nat_of_neg hm
    have hd := ((he.sub_const 1).div_const m).const_mul b
    have hne : b * ((0 - 1) / m) ≠ 0 := mul_ne_zero hb.ne' (div_ne_zero (by norm_num) hm.ne)
    simpa [Pi.div_def, clusterMean, growth, hm.ne, max_eq_right hm.le] using he.div hd hne
  · have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
    simpa [clusterMean, growth, div_eq_mul_inv, mul_comm, Function.comp_def] using hi.mul_const b⁻¹
  · have he := tendsto_exp_mul_nat_of_neg (neg_neg_of_pos hm)
    have hd := (he.const_sub 1).const_mul b
    have hne : b * (1 - (0 : ℝ)) ≠ 0 := by simpa using hb.ne'
    have hh := (tendsto_const_nhds (x := m) (f := atTop (α := ℕ))).div hd hne
    simp only [sub_zero, mul_one] at hh
    rw [max_eq_left hm.le]
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have he' : exp (m * n) ≠ 1 := (Real.one_lt_exp_iff.mpr (mul_pos hm hn')).ne'
    change m / (b * (1 - exp (-m * n))) = clusterMean b m n
    simp only [clusterMean, growth, hm.ne', ↓reduceIte, neg_mul, exp_neg]
    field_simp [hb.ne', hm.ne', (exp_pos (m * n)).ne', sub_ne_zero.mpr he']

/-- For a Feller branching diffusion with coefficient `b > 0`, real drift `m` and initial
mass `x ≥ 0`, the probability of nonzero mass at integer time `n` tends to
`1 - exp (-(max m 0 / b) x)`. In particular both negative and zero drift give limit zero.
Sources: W. Feller, *Two singular diffusion problems*, Ann. of Math. 54 (1951), 173–182;
M. M. Osmond, S. P. Otto and G. Martin, Genetics 214 (2020), Eq. (4) for `b = 1/2`, `x = 1`. -/
theorem tendsto_transitionKernel_survival {b : ℝ} (hb : 0 < b) (m : ℝ) (x : ℝ≥0) :
    Tendsto (fun n : ℕ => 1 - (transitionKernel b m n x).real {0}) atTop
      (𝓝 (1 - exp (-(max m 0 / b * x)))) := by
  have he := (Real.continuous_exp.tendsto _).comp ((tendsto_clusterMean hb m).mul_const (x : ℝ)).neg
  refine (he.const_sub 1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [measureReal_def, transitionKernel_singleton_zero hb (by exact_mod_cast hn),
    ENNReal.toReal_ofReal (exp_pos _).le]
  rfl

/-- For real growth `m`, the extinction weight of initial mass `y` in the variance-one Feller
model is `h(y) = exp (-(2 max(m,0)) y)`. For every `u ≥ 0`, the ordinary generator applied to
`h(y) exp (-u y)` equals `h(y)` times the exponential-test generator with drift `-|m|`.
Thus extinction conditioning uses the decline magnitude even when the unconditioned drift is
positive. At `u = 0` this also gives harmonicity of the extinction weight.
Sources: derived here from the Feller transition generator and its survival limit above;
Osmond, Otto and Martin (2020), Eq. (3), genotype fated for extinction. -/
theorem hasPointwiseGenerator_extinctionWeighted {u : ℝ} (hu : 0 ≤ u) (m : ℝ) :
    HasPointwiseGenerator (1 / 2) m
      (fun y => exp (-(2 * max m 0 * y)) * exp (-(u * y)))
      (fun y => exp (-(2 * max m 0 * y)) * (y * (u ^ 2 / 2 + |m| * u) * exp (-(u * y)))) := by
  let c := 2 * max m 0
  have hsum (y : ℝ≥0) : exp (-(c * y)) * exp (-(u * y)) = exp (-((c + u) * y)) := by
    rw [← exp_add]
    congr 1
    ring
  have hquad : (1 / 2 : ℝ) * (c + u) ^ 2 - m * (c + u) = u ^ 2 / 2 + |m| * u := by
    rcases le_total m 0 with hm | hm
    · simp only [c, max_eq_right hm, abs_of_nonpos hm]
      ring
    · simp only [c, max_eq_left hm, abs_of_nonneg hm]
      ring
  have hg := hasPointwiseGenerator_exp_neg_mul (r := m) (by norm_num : (0 : ℝ) < 1 / 2)
    (show 0 ≤ c + u by dsimp [c]; positivity)
  intro y
  change HasDerivWithinAt (fun t => ∫ z, exp (-(c * z)) * exp (-(u * z))
    ∂(transitionKernel (1 / 2) m t y)) _ _ _
  simp_rw [hsum]
  apply (hg y).congr_deriv
  change (y : ℝ) * (1 / 2 * (c + u) ^ 2 - m * (c + u)) * exp (-((c + u) * y)) = _
  rw [hquad, ← hsum y]
  dsimp [c]
  ring

end MathlibExt.Probability.FellerBranchingDiffusion
