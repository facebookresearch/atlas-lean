/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.PrivateERMAndSCO
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Probability.Kernel.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Tests for private ERM and DP-SCO setup

The setup theorem applied to a sign-flipping linear loss on the unit ball in one
dimension, with the uniform measure on `Fin 2` and a constant Dirac mechanism:
compactness, attained minima, unique projection onto the ball, and the tight
gradient-sum sensitivity bound on one-row-differing datasets, in both the gradient
and the subgradient cases.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Cslib.Crypto.Privacy CSLibExt.MachineLearning.GeneralizationBounds
open CSLibExt.MachineLearning.PrivateConvexOptimization
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace CSLibExtTest.ComputerScience.PrivateERMAndSCO

abbrev E := EuclideanSpace ℝ (Fin 1)

noncomputable abbrev c : E := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

noncomputable abbrev W : Set E := Metric.closedBall 0 1

noncomputable abbrev tloss : E → Fin 2 → ℝ :=
  fun w z => ⟪if z = 0 then c else -c, w⟫

noncomputable abbrev tnu : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : Fin 2) + Measure.dirac 1)

instance tnu_isProbabilityMeasure : IsProbabilityMeasure tnu := ⟨by
  have h2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
  have hdirac : ∀ a : Fin 2, Measure.dirac a Set.univ = 1 := fun a => by simp
  simp only [tnu, smul_apply, add_apply, hdirac, one_add_one_eq_two, smul_eq_mul, h2]
⟩

private theorem hc_norm : ‖c‖ = 1 := by
  have h : ‖(PiLp.single 2 (0 : Fin 1) (1 : ℝ) : E)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  exact h

private theorem hnegc_norm : ‖-c‖ = 1 := by
  rw [norm_neg, hc_norm]

private theorem hcW : c ∈ W := by
  simp only [W, Metric.mem_closedBall, dist_eq_norm, sub_zero, hc_norm, le_refl]

private theorem hWne : W.Nonempty := ⟨0, by simp [W, Metric.mem_closedBall]⟩

private theorem hWclosed : IsClosed W := Metric.isClosed_closedBall

private theorem hWconvex : Convex ℝ W := convex_closedBall _ _

private theorem hWdiam : ∀ u ∈ W, ∀ v ∈ W, dist u v ≤ ((2 : ℝ≥0) : ℝ) := by
  intro u hu v hv
  have hu' : dist u 0 ≤ 1 := Metric.mem_closedBall.mp hu
  have hv' : dist v 0 ≤ 1 := Metric.mem_closedBall.mp hv
  have htri := dist_triangle u 0 v
  rw [dist_comm 0 v] at htri
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  linarith

private theorem convex_inner (v : E) : ConvexOn ℝ W (fun w => ⟪v, w⟫) := by
  refine ⟨hWconvex, ?_⟩
  intro x _ y _ a b _ _ _
  have heq : ∀ (x y : E) (a b : ℝ), ⟪v, a • x + b • y⟫ = a * ⟪v, x⟫ + b * ⟪v, y⟫ := by
    intro x y a b
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  change ⟪v, a • x + b • y⟫ ≤ a • ⟪v, x⟫ + b • ⟪v, y⟫
  rw [heq]
  simp [smul_eq_mul]

private theorem hloss_convex :
    ∀ z : Fin 2, ConvexOn ℝ W (fun w => ⟪if z = 0 then c else -c, w⟫) := by
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [ite_eq_left rfl]
    exact convex_inner c
  · rw [ite_eq_right hz]
    exact convex_inner (-c)

private theorem lip_inner (v : E) (hv : ‖v‖ = 1) :
    LipschitzOnWith 1 (fun w => ⟪v, w⟫) W := by
  apply LipschitzOnWith.of_dist_le_mul
  intro w _ w' _
  have heq : ⟪v, w⟫ - ⟪v, w'⟫ = ⟪v, w - w'⟫ := (inner_sub_right _ _ _).symm
  have hcs : ‖⟪v, w - w'⟫‖ ≤ ‖v‖ * ‖w - w'‖ := norm_inner_le_norm _ _
  rw [hv, ← dist_eq_norm, one_mul] at hcs
  change dist ⟪v, w⟫ ⟪v, w'⟫ ≤ ((1 : ℝ≥0) : ℝ) * dist w w'
  rw [Real.dist_eq, ← Real.norm_eq_abs, heq, NNReal.coe_one, one_mul]
  exact hcs

private theorem hloss_lip :
    ∀ z : Fin 2, LipschitzOnWith 1 (fun w => ⟪if z = 0 then c else -c, w⟫) W := by
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [ite_eq_left rfl]
    exact lip_inner c hc_norm
  · rw [ite_eq_right hz]
    exact lip_inner (-c) hnegc_norm

private theorem hloss_meas :
    ∀ w ∈ W, Measurable (fun z : Fin 2 => ⟪if z = 0 then c else -c, w⟫) :=
  fun _ _ => measurable_of_countable _

private theorem hloss_finite :
    ∃ w ∈ W, Integrable (fun z : Fin 2 => ⟪if z = 0 then c else -c, w⟫) tnu := by
  refine ⟨0, by simp [W, Metric.mem_closedBall], ?_⟩
  have h0 : (fun z : Fin 2 => ⟪if z = 0 then c else -c, (0 : E)⟫) = fun _ => (0 : ℝ) :=
    funext fun z => inner_zero_right _
  rw [h0]
  exact integrable_const _

private noncomputable abbrev wstar : W := ⟨c, hcW⟩

private theorem hpriv :
    DifferentiallyPrivate hammingAdj
      (fun S : Fin 2 → Fin 2 =>
        Kernel.const (Fin 2 → Fin 2) (Measure.dirac wstar) S)
      0 0 := by
  intro x y _ S _
  simp only [Kernel.const_apply, Real.exp_zero, ENNReal.ofReal_one, one_mul, add_zero,
    le_refl]

private theorem hneighbors : hammingAdj (0 : Fin 2 → Fin 2) (Pi.single 0 1) := by
  right
  refine ⟨0, fun j hj => ?_⟩
  rw [Pi.single_eq_of_ne hj]
  rfl

private theorem hnorm_g :
    ∀ w ∈ W, ∀ z : Fin 2, ‖(if z = 0 then c else -c : E)‖ ≤ ((1 : ℝ≥0) : ℝ) := by
  intro w _ z
  by_cases hz : z = 0
  · subst hz
    rw [ite_eq_left rfl, hc_norm, NNReal.coe_one]
  · rw [ite_eq_right hz, hnegc_norm, NNReal.coe_one]

private theorem hasGradientAt_inner (v w : E) : HasGradientAt (fun x => ⟪v, x⟫) v w := by
  rw [hasGradientAt_iff_isLittleO]
  have hfun : ∀ x' : E, ⟪v, x'⟫ - ⟪v, w⟫ - ⟪v, x' - w⟫ = 0 := by
    intro x'
    rw [inner_sub_right]
    ring
  simp only [hfun]
  exact Asymptotics.isLittleO_zero _ _

private theorem hgrad_g : ∀ w ∈ W, ∀ z : Fin 2,
    HasGradientAt (fun v => ⟪if z = 0 then c else -c, v⟫) (if z = 0 then c else -c) w := by
  intro w _ z
  by_cases hz : z = 0
  · subst hz
    rw [ite_eq_left rfl]
    exact hasGradientAt_inner c w
  · rw [ite_eq_right hz]
    exact hasGradientAt_inner (-c) w

private theorem inner_subgrad (v : E) :
    ∀ w ∈ W, ∀ x ∈ W, ⟪v, w⟫ + ⟪v, x - w⟫ ≤ ⟪v, x⟫ := by
  intro w _ x _
  rw [inner_sub_right]
  linarith

private theorem hsubgrad_g : ∀ w ∈ W, ∀ z : Fin 2, ∀ v ∈ W,
    ⟪if z = 0 then c else -c, w⟫ + ⟪if z = 0 then c else -c, v - w⟫ ≤
      ⟪if z = 0 then c else -c, v⟫ := by
  intro w hw z v hv
  by_cases hz : z = 0
  · subst hz
    rw [ite_eq_left rfl]
    exact inner_subgrad c w hw v hv
  · rw [ite_eq_right hz]
    exact inner_subgrad (-c) w hw v hv

private theorem setup_conjunction :
    IsCompact W ∧
    (∀ w ∈ W, Integrable (tloss w) tnu) ∧
    (∀ S : Fin 2 → Fin 2, ContinuousOn (empiricalRisk tloss S) W) ∧
    ContinuousOn (risk tloss tnu) W ∧
    (∃ empiricalMin : (Fin 2 → Fin 2) → W, ∃ populationMin : W,
      (∀ S : Fin 2 → Fin 2, IsMinOn (empiricalRisk tloss S) W
        (empiricalMin S : E)) ∧
      IsMinOn (risk tloss tnu) W (populationMin : E) ∧
      (∀ S : Fin 2 → Fin 2, Integrable (fun w : W ↦
        empiricalRisk tloss S (w : E)) (Kernel.const (Fin 2 → Fin 2)
        (Measure.dirac wstar) S)) ∧
      (∀ S : Fin 2 → Fin 2, Integrable (fun w : W ↦
        risk tloss tnu (w : E)) (Kernel.const
        (Fin 2 → Fin 2) (Measure.dirac wstar) S)) ∧
      Integrable
        (fun S : Fin 2 → Fin 2 ↦ ∫ w : W,
          risk tloss tnu (w : E) ∂Kernel.const
          (Fin 2 → Fin 2) (Measure.dirac wstar) S)
        (Measure.pi (fun _ : Fin 2 ↦ tnu)) ∧
      (∀ S : Fin 2 → Fin 2, excessEmpiricalRisk tloss
        (Kernel.const (Fin 2 → Fin 2) (Measure.dirac wstar)) S =
        (∫ w : W, empiricalRisk tloss S (w : E) ∂Kernel.const (Fin 2 → Fin 2)
          (Measure.dirac wstar) S) -
          empiricalRisk tloss S (empiricalMin S : E)) ∧
      excessPopulationRisk tloss tnu
        (Kernel.const (Fin 2 → Fin 2) (Measure.dirac wstar)) =
        (∫ S : Fin 2 → Fin 2, (∫ w : W,
          risk tloss tnu (w : E) ∂Kernel.const
          (Fin 2 → Fin 2) (Measure.dirac wstar) S)
          ∂Measure.pi (fun _ : Fin 2 ↦ tnu)) -
          risk tloss tnu (populationMin : E)) ∧
    (∀ u : E, ∃! p : W,
      ∀ v : W, dist u (p : E) ≤ dist u (v : E)) ∧
    (∀ g : E → Fin 2 → E,
      (∀ w ∈ W, ∀ z : Fin 2, ‖g w z‖ ≤ ((1 : ℝ≥0) : ℝ)) →
      ((∀ w ∈ W, ∀ z : Fin 2, HasGradientAt (fun v ↦ tloss v z) (g w z) w) ∨
        (∀ w ∈ W, ∀ z : Fin 2, ∀ v ∈ W,
          tloss w z + ⟪g w z, v - w⟫ ≤ tloss v z)) →
      ∀ w ∈ W, ∀ S S' : Fin 2 → Fin 2, hammingAdj S S' →
        ‖(∑ i, g w (S i)) - ∑ i, g w (S' i)‖ ≤ 2 * ((1 : ℝ≥0) : ℝ)) := by
  let : NeZero 2 := ⟨by norm_num⟩
  exact private_erm_and_sco_setup W 2 1 tloss tnu hWne
    hWclosed hWconvex hWdiam hloss_convex hloss_lip hloss_meas hloss_finite
    (Kernel.const (Fin 2 → Fin 2) (Measure.dirac wstar)) 0 0 le_rfl hpriv

theorem test_closedBall_compact : IsCompact W := setup_conjunction.1

theorem test_empirical_min_attained :
    ∃ p : W, IsMinOn (empiricalRisk tloss (0 : Fin 2 → Fin 2)) W (p : E) := by
  obtain ⟨empMin, -, hempMin, -, -, -, -, -, -⟩ := setup_conjunction.2.2.2.2.1
  exact ⟨empMin _, hempMin _⟩

theorem test_population_min_attained :
    ∃ p : W, IsMinOn (risk tloss tnu) W (p : E) := by
  obtain ⟨-, popMin, -, hpopMin, -, -, -, -, -⟩ := setup_conjunction.2.2.2.2.1
  exact ⟨popMin, hpopMin⟩

theorem test_projection_unique (p q : W)
    (hp : ∀ v : W, dist ((2 : ℝ) • c) (p : E) ≤ dist ((2 : ℝ) • c) (v : E))
    (hq : ∀ v : W, dist ((2 : ℝ) • c) (q : E) ≤ dist ((2 : ℝ) • c) (v : E)) :
    p = q := by
  exact ExistsUnique.unique (setup_conjunction.2.2.2.2.2.1 _) hp hq

theorem test_projection_value (p : W)
    (hp : ∀ v : W, dist ((2 : ℝ) • c) (p : E) ≤ dist ((2 : ℝ) • c) (v : E)) :
    (p : E) = c := by
  have hPc : ∀ v : W, dist ((2 : ℝ) • c) c ≤ dist ((2 : ℝ) • c) (v : E) := by
    intro v
    have hlhs : dist ((2 : ℝ) • c) c = 1 := by
      rw [dist_eq_norm]
      have h2sub : (2 : ℝ) • c - c = c := by rw [two_smul]; abel
      rw [h2sub, hc_norm]
    have hv1 : ‖(v : E)‖ ≤ 1 := by
      have hmem : dist (v : E) 0 ≤ 1 := Metric.mem_closedBall.mp v.2
      rwa [dist_eq_norm, sub_zero] at hmem
    have h2c : ‖(2 : ℝ) • c‖ = 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hc_norm,
        mul_one]
    have hrev : |‖(2 : ℝ) • c‖ - ‖(v : E)‖| ≤ ‖(2 : ℝ) • c - (v : E)‖ :=
      abs_norm_sub_norm_le _ _
    rw [h2c] at hrev
    have hnn : (0 : ℝ) ≤ 2 - ‖(v : E)‖ := by linarith
    rw [abs_of_nonneg hnn] at hrev
    rw [hlhs, dist_eq_norm]
    linarith
  have heq : p = ⟨c, hcW⟩ := ExistsUnique.unique (setup_conjunction.2.2.2.2.2.1 _) hp hPc
  exact Subtype.ext_iff.mp heq

theorem test_sensitivity_gradient :
    ‖(∑ i, (fun _ z => if z = 0 then c else -c) (c : E) ((0 : Fin 2 → Fin 2) i)) -
      ∑ i, (fun _ z => if z = 0 then c else -c) (c : E)
        ((Pi.single 0 1 : Fin 2 → Fin 2) i)‖ ≤
      2 * ((1 : ℝ≥0) : ℝ) :=
  setup_conjunction.2.2.2.2.2.2 (fun _ z => if z = 0 then c else -c) hnorm_g
    (Or.inl hgrad_g) c hcW (0 : Fin 2 → Fin 2) (Pi.single 0 1) hneighbors

theorem test_sensitivity_subgradient :
    ‖(∑ i, (fun _ z => if z = 0 then c else -c) (c : E) ((0 : Fin 2 → Fin 2) i)) -
      ∑ i, (fun _ z => if z = 0 then c else -c) (c : E)
        ((Pi.single 0 1 : Fin 2 → Fin 2) i)‖ ≤
      2 * ((1 : ℝ≥0) : ℝ) :=
  setup_conjunction.2.2.2.2.2.2 (fun _ z => if z = 0 then c else -c) hnorm_g
    (Or.inr hsubgrad_g) c hcW (0 : Fin 2 → Fin 2) (Pi.single 0 1) hneighbors

theorem test_sensitivity_tight :
    ‖(∑ i, (fun _ z => if z = 0 then c else -c) (c : E) ((0 : Fin 2 → Fin 2) i)) -
      ∑ i, (fun _ z => if z = 0 then c else -c) (c : E)
        ((Pi.single 0 1 : Fin 2 → Fin 2) i)‖ =
      2 * ((1 : ℝ≥0) : ℝ) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have e0 : (fun _ z => if z = 0 then c else -c) (c : E) (0 : Fin 2) = c := ite_eq_left rfl
  have e1 : (fun _ z => if z = 0 then c else -c) (c : E) (1 : Fin 2) = -c := ite_eq_right h10
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Pi.zero_apply, Pi.zero_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne h10, e0, e1]
  have h2c : c + c - (-c + c) = (2 : ℝ) • c := by
    rw [two_smul]
    abel
  rw [h2c, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hc_norm,
    NNReal.coe_one]

end CSLibExtTest.ComputerScience.PrivateERMAndSCO
