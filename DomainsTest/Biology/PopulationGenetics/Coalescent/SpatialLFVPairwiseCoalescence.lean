/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.SpatialLFVPairwiseCoalescence
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tests for pairwise coalescence in the Gaussian spatial Λ-Fleming–Viot process

Exact values of the pair coalescence rate (its value at distance `0`, its halving at
`d = 4θ² log 2`, and the factor `e^{-1}` at `d = 4θ²`), the Gaussian overlap integral for
coincident lineages, the normalization of the parental density, the disc overlap kernel
(positive for coincident lineages, zero at distance `2R`), the habitat-area factor on a disc of
area `π`, the generator on the not-yet-coalesced indicator, a witness that the transition-law
characterization is satisfiable (`λ = 0`), a proof that constant laws are not transition laws when
`λ > 0`, the exact Laplace-transform equation at `s = 0` and the Gaussian generator on `f_1` at
coincident lineages (`-15π/7`), and a witness for the non-coalescing pair process (`λ = 0`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.SpatialLFVPairwiseCoalescence

open Domains.Biology.PopulationGenetics.Coalescent.SpatialLFVPairwiseCoalescence

/-- At distance `0` the pair coalescence rate is `π θ² u₀² λ`. -/
example (lam u₀ θ : ℝ) : pairCoalescenceRate lam u₀ θ 0 = π * θ ^ 2 * u₀ ^ 2 * lam := by
  simp [pairCoalescenceRate]

/-- The rate halves at squared distance `4θ² log 2` (here `θ = u₀ = λ = 1`). -/
example : pairCoalescenceRate 1 1 1 (4 * log 2) = π / 2 := by
  simp only [pairCoalescenceRate]
  rw [show -(4 * log 2) / (4 * 1 ^ 2) = -log 2 by ring, exp_neg, exp_log two_pos]
  ring

/-- At squared distance `4θ²` the rate is `e^{-1}` times its value at distance `0`. -/
example (lam u₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    pairCoalescenceRate lam u₀ θ (4 * θ ^ 2) = pairCoalescenceRate lam u₀ θ 0 * exp (-1) := by
  simp only [pairCoalescenceRate]
  rw [show -(4 * θ ^ 2) / (4 * θ ^ 2) = -1 by field_simp]
  simp

/-- Coincident lineages: `∫ p(x, z)² dz = π θ² u₀²`, here `π` for `θ = u₀ = 1`. -/
example (x : Plane) : ∫ z, gaussianImpact 1 1 x z * gaussianImpact 1 1 x z = π := by
  rw [integral_gaussianImpact_mul_gaussianImpact 1 one_ne_zero x x]
  simp

/-- The rate as the event intensity times the overlap integral, at distance `0`. -/
example (lam : ℝ) (x : Plane) :
    lam * ∫ z, gaussianImpact 1 1 x z * gaussianImpact 1 1 x z = π * lam := by
  rw [lam_mul_integral_eq_pairCoalescenceRate lam 1 one_ne_zero x x]
  simp [pairCoalescenceRate]

/-- The parental density of standard deviation `2` integrates to one. -/
example (z : Plane) : ∫ w, parentalDensity 2 z w = 1 :=
  integral_parentalDensity two_ne_zero z

/-- Coincident lineages under disc events: the overlap is the full disc, of area `π R²`. -/
example (u : ℝ) {R : ℝ} (hR : 0 ≤ R) (x : Plane) :
    ∫ z, discImpact u R x z * discImpact u R x z = u ^ 2 * (π * R ^ 2) := by
  rw [integral_discImpact_mul_discImpact, inter_self, Measure.real,
    EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ← ENNReal.ofReal_pow hR,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal pi_pos.le]
  ring

private lemma norm_single_two : ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ)‖ = 2 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

/-- Lineages at distance exactly `2R` (here `R = 1`) are never hit by the same disc event. -/
example (u : ℝ) :
    ∫ z, discImpact u 1 0 z * discImpact u 1 (EuclideanSpace.single 0 2) z = 0 := by
  rw [integral_discImpact_mul_discImpact, discOverlap_eq_zero, mul_zero]
  rw [dist_comm, dist_zero_right, norm_single_two]
  norm_num

/-- The habitat-area factor is detected on the unit disc, whose area is `π ≠ 1`. -/
example (x y : Plane) :
    1 * volume.real (Metric.ball (0 : Plane) 1) *
        uniformPairHitProbability 1 1 (Metric.ball 0 1) x y ≠
      1 * uniformPairHitProbability 1 1 (Metric.ball 0 1) x y := by
  have h0 : volume (Metric.ball (0 : Plane) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have htop : volume (Metric.ball (0 : Plane) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [Ne, lam_mul_area_mul_uniformPairHitProbability_eq_iff one_ne_zero one_ne_zero 1 h0 htop,
    Measure.real, EuclideanSpace.volume_ball_fin_two]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal pi_pos.le]
  exact fun h => by linarith [two_le_pi]

/-- The bounded-habitat rate on the unit disc is `λ ∫_A p p`, for any lineage positions. -/
example (lam : ℝ) (x y : Plane) :
    lam * volume.real (Metric.ball (0 : Plane) 1) *
        uniformPairHitProbability 1 1 (Metric.ball 0 1) x y =
      lam * ∫ z in Metric.ball 0 1, gaussianImpact 1 1 x z * gaussianImpact 1 1 y z :=
  lam_mul_area_mul_uniformPairHitProbability lam 1 1
    (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne x y

/-- The generator kills a pair at coincident positions at rate `π θ² u₀² λ` (here `π`). -/
example (x : Plane) :
    pairGenerator 1 1 1 (gaussianParentLaw 1) (notCoalesced.indicator 1) (.inl (x, x)) = -π := by
  rw [pairGenerator_indicator_notCoalesced 1 1 one_ne_zero
    (isProbabilityMeasure_gaussianParentLaw one_ne_zero)]
  simp [notCoalesced, pairSqDist, pairCoalescenceRate]

/-- The generator vanishes at the coalesced state. -/
example (f : PairState → ℝ) (lam u₀ θ : ℝ) (parent : Plane → Measure Plane) :
    pairGenerator lam u₀ θ parent f (.inr ()) = 0 := rfl

private lemma pairGenerator_zero (u₀ θ : ℝ) (parent : Plane → Measure Plane)
    (f : PairState → ℝ) : pairGenerator 0 u₀ θ parent f = 0 := by
  funext s
  rcases s with ⟨x, y⟩ | _ <;> simp [pairGenerator]

/-- Non-vacuity of `IsPairTransitionFamily`: with no events (`λ = 0`) the pair stays at its
starting state. -/
theorem isPairTransitionFamily_lam_zero (u₀ θ : ℝ) (parent : Plane → Measure Plane)
    (s₀ : PairState) :
    IsPairTransitionFamily (pairGenerator 0 u₀ θ parent) s₀ fun _ => Measure.dirac s₀ where
  isProbabilityMeasure _ := inferInstance
  dynkin f hf _ _ t _ := by
    simp only [pairGenerator_zero, Pi.zero_apply, integral_zero, intervalIntegral.integral_zero,
      add_zero]
    exact ⟨intervalIntegrable_const, integral_dirac' f s₀ hf.stronglyMeasurable⟩

/-- With events (`λ = θ = u₀ = 1`) a pair at coincident positions cannot stay put: constant laws
violate the integrated hazard identity `Pr(T₀ > 1) = 1 - π ∫_0^1 𝓜_u(1) du = 1 - π`. -/
example (x : Plane) :
    ¬ IsPairTransitionFamily (pairGenerator 1 1 1 (gaussianParentLaw 1)) (.inl (x, x))
      fun _ => Measure.dirac (.inl (x, x)) := by
  classical
  intro h
  have key := h.survival_eq_one_sub_integral_survivalMGF zero_le_one one_ne_zero
    (isProbabilityMeasure_gaussianParentLaw one_ne_zero) zero_le_one
  have hmem : (Sum.inl (x, x) : PairState) ∈ notCoalesced := ⟨_, rfl⟩
  have hNC : MeasurableSet notCoalesced := measurableSet_range_inl
  have hM : survivalMGF (Measure.dirac (Sum.inl (x, x) : PairState))
      (fun s => pairSqDist s / 4) notCoalesced 1 = 1 := by
    have hD : Measurable pairSqDist := Measurable.sumElim (by fun_prop) measurable_const
    rw [survivalMGF_eq, restrict_dirac' hNC]
    simp only [hmem, ↓reduceIte]
    have hm : Measurable fun ω : PairState => rexp (-1 * (pairSqDist ω / 4)) :=
      Real.measurable_exp.comp ((hD.div_const 4).const_mul (-1))
    rw [integral_dirac' _ _ hm.stronglyMeasurable]
    simp [pairSqDist]
  simp only [one_pow, mul_one] at key
  simp only [hM, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at key
  rw [Measure.real, Measure.dirac_apply' _ hNC, Set.indicator_of_mem hmem] at key
  simp only [Pi.one_apply, ENNReal.toReal_one] at key
  linarith [pi_pos]

/-- On the whole plane the habitat generator kills a pair at coincident positions at rate `π`
(`θ = u₀ = λ = 1`), as `pairGenerator` does. -/
example (x : Plane) : pairGeneratorOn univ 1 1 1 (gaussianParentLaw 1)
    (notCoalesced.indicator 1) (.inl (x, x)) = -π := by
  rw [pairGeneratorOn_indicator_notCoalesced univ 1 1 1
    (isProbabilityMeasure_gaussianParentLaw one_ne_zero)]
  simp only [Set.indicator_of_mem (show (Sum.inl (x, x) : PairState) ∈ notCoalesced from
    ⟨_, rfl⟩)]
  change -(1 * ∫ z in univ, gaussianImpact 1 1 x z * gaussianImpact 1 1 x z) = -π
  rw [Measure.restrict_univ, integral_gaussianImpact_mul_gaussianImpact 1 one_ne_zero x x]
  simp

/-- Non-vacuity of `IsPairTransitionFamily` for the habitat generator: with no events
(`λ = 0`) the pair stays at its starting state. -/
example (A : Set Plane) (u₀ θ : ℝ) (parent : Plane → Measure Plane) (s₀ : PairState) :
    IsPairTransitionFamily (pairGeneratorOn A 0 u₀ θ parent) s₀ fun _ => Measure.dirac s₀ where
  isProbabilityMeasure _ := inferInstance
  dynkin f hf _ _ t _ := by
    have h0 : pairGeneratorOn A 0 u₀ θ parent f = 0 := by
      funext s
      rcases s with ⟨x, y⟩ | _ <;> simp [pairGeneratorOn]
    simp only [h0, Pi.zero_apply, integral_zero, intervalIntegral.integral_zero, add_zero]
    exact ⟨intervalIntegrable_const, integral_dirac' f s₀ hf.stronglyMeasurable⟩

/-- At `s = 0` the right-hand side of the exact Laplace-transform equation is
`-π θ² u₀² λ 𝓜(1)`, the source's Eq. (38) (here for any function `M`). -/
example (lam u₀ θ : ℝ) (M : ℝ → ℝ) :
    laplaceRHS lam u₀ θ M 0 = -(π * θ ^ 2 * u₀ ^ 2 * lam * M 1) := by
  simp only [laplaceRHS]
  norm_num
  ring

private lemma laplaceTest_inl_self (θ r : ℝ) (x : Plane) :
    laplaceTest θ r (.inl (x, x)) = 1 := by
  simp [laplaceTest, Set.indicator_of_mem (show (Sum.inl (x, x) : PairState) ∈ notCoalesced from
    ⟨_, rfl⟩), pairSqDist]

/-- The Gaussian generator on `f_1` at coincident lineages (`θ = u₀ = λ = 1`): `4π (1/2 - 1 - 2/7)
+ π = -15π/7`, from the jump terms at `s/(1+s) = 1/2` and `1 + s/(3s+4) = 8/7`. -/
example (x : Plane) :
    pairGenerator 1 1 1 (gaussianParentLaw 1) (laplaceTest 1 1) (.inl (x, x)) = -(15 * π / 7) := by
  rw [pairGenerator_gaussianParentLaw_laplaceTest 1 1 one_ne_zero zero_le_one]
  simp only [laplaceTest_inl_self]
  ring

/-- At `s = 0` the Gaussian generator on `f_0 = 𝟙{not coalesced}` recovers the coalescence rate
`π θ² u₀² λ` at coincident lineages (here `π` for `θ = u₀ = λ = 1`). -/
example (x : Plane) :
    pairGenerator 1 1 1 (gaussianParentLaw 1) (laplaceTest 1 0) (.inl (x, x)) = -π := by
  rw [pairGenerator_gaussianParentLaw_laplaceTest 1 1 one_ne_zero le_rfl]
  simp only [laplaceTest_inl_self]
  ring

/-- Non-vacuity of `IsNonCoalescingPairProcess`: with no events (`λ = 0`) the constant process
solves the martingale problem. -/
example (u₀ θ : ℝ) (parent : Plane → Measure Plane) (x₀ y₀ : Plane) :
    IsNonCoalescingPairProcess 0 u₀ θ parent x₀ y₀ (Measure.dirac ())
      ⟨fun _ => (inferInstance : MeasurableSpace Unit), fun _ _ _ => le_rfl, fun _ => le_rfl⟩
      fun _ _ => (x₀, y₀) where
  measurable := measurable_const
  adapted _ := measurable_const
  start _ := rfl
  martingale f _ _ _ s t _ _ := by
    have h0 : nonCoalescingGenerator 0 u₀ θ parent f = 0 := by
      funext p; simp [nonCoalescingGenerator]
    simp only [h0, Pi.zero_apply, intervalIntegral.integral_zero, sub_zero]
    rw [condExp_const le_rfl]

end DomainsTest.Biology.PopulationGenetics.Coalescent.SpatialLFVPairwiseCoalescence
